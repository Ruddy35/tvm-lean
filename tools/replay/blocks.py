"""The parts of a TON block that a transaction depends on (crypto/block/block.tlb): the header, the random
seed, the transactions of every account, the shards of a masterchain block, the configuration."""
import hashlib

from cells import Builder, Slice, dict_get, dict_items, parse

MC, MC_SHARD = -1, -(1 << 63)
MAX_U64 = 1 << 64


def skip_currencies(s):
    s.grams()
    s.maybe_ref()


def ext_blk_ref(s):
    """(end_lt, seqno, root hash, file hash)."""
    return s.uint(64), s.uint(32), s.bytes(32), s.bytes(32)


def signed64(x):
    return x - MAX_U64 if x >> 63 else x


class Block:
    """`id` is (workchain, shard, seqno, root hash, file hash); the hash of the file is checked, or of the root."""

    def __init__(self, boc, id_=None):
        self.root = parse(boc)[0]
        if id_ and hashlib.sha256(boc).digest() != id_[4] and self.root.hash() != id_[3]:
            raise ValueError("the block does not have the hash asked for")
        self.id = id_
        s = self.root.slice()
        if s.uint(32) != 0x11ef55aa:
            raise ValueError("not a block")
        s.uint(32)
        info, _flow, _update, extra = (s.next_ref() for _ in range(4))
        s = info.slice()
        if s.uint(32) != 0x9bc7a987:
            raise ValueError("not a block header")
        s.uint(32)
        self.not_master, self.after_merge, _bs, self.after_split = (s.uint(1) for _ in range(4))
        s.uint(2)
        self.key_block, vert = s.uint(1), s.uint(1)
        flags = s.uint(8)
        self.seqno = s.uint(32)
        s.uint(32)
        s.uint(2)
        pfx = s.uint(6)
        self.wc, shard = s.sint(32), s.uint(64)
        self.shard = signed64(shard | 1 << (63 - pfx))
        self.utime, self.start_lt, self.end_lt = s.uint(32), s.uint(64), s.uint(64)
        s.uint(96)
        self.prev_key_seqno = s.uint(32)
        self.software = (s.uint(8), s.uint(32), s.uint(64))[1:] if flags & 1 else None
        self.master_ref = ext_blk_ref(s.next_ref().slice()) if self.not_master else None
        prev = s.next_ref().slice()
        self.prev = [ext_blk_ref(prev.next_ref().slice()) for _ in range(2)] if self.after_merge else [ext_blk_ref(prev)]
        s = extra.slice()
        if s.uint(32) != 0x4a33f6fd:
            raise ValueError("not a block extra")
        s.next_ref()
        s.next_ref()
        self.account_blocks = s.next_ref()
        self.rand_seed = s.bytes(32)
        s.uint(256)
        self.custom = s.maybe_ref()

    def prev_ids(self):
        """The blocks whose states the transactions start from."""
        out = []
        for i, p in enumerate(self.prev):
            sh = self.shard
            u = sh % MAX_U64
            low = u & -u
            if self.after_merge:
                sh = signed64((u - (low >> 1)) if i == 0 else (u + (low >> 1)))
            elif self.after_split:
                sh = signed64((u & ~low) | low << 1)
            out.append((self.wc, sh, p[1], p[2], p[3]))
        return out

    def prev_of(self, addr):
        ids = self.prev_ids()
        if len(ids) == 1:
            return ids[0]
        u = self.shard % MAX_U64
        return ids[1] if int.from_bytes(addr[:8], "big") >= u else ids[0]

    def accounts(self):
        """[(address, [transaction cell in the order of lt])]."""
        s = self.account_blocks.slice()
        root = s.maybe_ref()
        out = []
        for key, v in dict_items(root, 256, skip_currencies):
            if v.uint(4) != 5:
                raise ValueError("not an account block")
            addr = v.bytes(32)
            out.append((addr, [t.next_ref() for _, t in dict_items(v, 64, skip_currencies)]))
        return out

    def config(self):
        """The root of the configuration dictionary of a key block."""
        if not self.key_block or self.custom is None:
            return None
        s = self.custom.slice()
        if s.uint(16) != 0xcca5 or not s.uint(1):
            return None
        # shard_hashes shard_fees prev_blk_signatures.. config:key_block?ConfigParams: config_addr:bits256 config:^Cell
        # the last 256 bits of the cell and its last reference
        s.pos = s.end - 256
        return s.cell.refs[-1]


def shards_of(data):
    """The shard blocks in the answer to `getAllShardsInfo`: [(workchain, shard, seqno, root hash, file hash)]."""
    root = parse(data)[0]
    s = root.slice()
    hm = s.maybe_ref()
    out = []
    for wc, v in dict_items(hm, 32):
        wc = wc - (1 << 32) if wc >> 31 else wc

        def go(c, prefix, depth):
            t = c.slice()
            if t.uint(1):
                go(t.next_ref(), prefix << 1, depth + 1)
                go(t.next_ref(), prefix << 1 | 1, depth + 1)
                return
            if t.uint(4) not in (0xa, 0xb):
                raise ValueError("not a shard descriptor")
            seqno = t.uint(32)
            t.uint(32 + 64 + 64)
            shard = (prefix << 1 | 1) << (63 - depth)
            out.append((wc, signed64(shard), seqno, t.bytes(32), t.bytes(32)))
        go(v.next_ref(), 0, 0)
    return out


class Transaction:
    """The fields of a transaction the replay needs."""

    def __init__(self, cell):
        self.cell = cell
        s = cell.slice()
        if s.uint(4) != 7:
            raise ValueError("not a transaction")
        self.addr, self.lt = s.bytes(32), s.uint(64)
        self.prev_hash, self.prev_lt, self.now = s.bytes(32), s.uint(64), s.uint(32)
        self.out_count, self.orig_status, self.end_status = s.uint(15), s.uint(2), s.uint(2)
        msgs = s.next_ref().slice()
        self.in_msg = msgs.maybe_ref()
        u = cell.refs[1 + (len(cell.refs) - 3)].slice()
        if u.uint(8) != 0x72:
            raise ValueError("not a state update")
        self.old_hash, self.new_hash = u.bytes(32), u.bytes(32)
        self.descr = cell.refs[-1]
        d = self.descr.slice()
        tag = d.uint(4)
        self.kind = {0: "ord", 1: "storage", 2: "tick", 3: "tock"}.get(tag, "split-merge")


def message_op(tx):
    """How the transaction starts, to choose different ones: (kind, bounced, the first 32 bits of the body)."""
    if tx.in_msg is None:
        return (tx.kind, 0, None)
    try:
        s = tx.in_msg.slice()
        ext = s.uint(1)
        bounced = 0
        if ext:
            s.uint(1)
            return ("ext", 0, None)
        s.uint(2)
        bounced = s.uint(1)

        def addr():
            t = s.uint(2)
            if t == 1:
                s.uint(s.uint(9))
            elif t >= 2:
                if s.uint(1):
                    s.uint(s.uint(5))
                if t == 2:
                    s.uint(8 + 256)
                else:
                    s.uint(s.uint(9) + 32)
        addr()
        addr()
        s.grams()
        s.maybe_ref()
        s.grams()
        s.grams()
        s.uint(64 + 32)
        if s.uint(1):
            if s.uint(1):
                s.next_ref()
            else:
                return ("deploy", bounced, None)
        b = s.next_ref().slice() if s.uint(1) else s
        if bounced and b.left() >= 32:
            b.uint(32)
        return ("int", bounced, b.uint(32) if b.left() >= 32 else None)
    except ValueError:
        return ("?", 0, None)


def shard_account(account, last_hash, last_lt):
    """`account_descr$_ account:^Account last_trans_hash:bits256 last_trans_lt:uint64 = ShardAccount`."""
    return Builder().add_ref(account).raw(last_hash).uint(last_lt, 64).cell()


def vm_stack_entry_prev_blocks(last, key, hundreds):
    """The `VmStackValue` of c7[13] (`ConfigInfo::get_prev_blocks_info`, crypto/block/mc-config.cpp): blocks are
    (workchain, shard, seqno, root hash, file hash)."""
    def int_entry(x):
        # vm_stk_tinyint#01, or vm_stk_int#0201_ value:int257
        if -(1 << 63) <= x < 1 << 63:
            return Builder().uint(1, 8).sint(x, 64).cell()
        return Builder().uint(0x0100, 15).sint(x, 257).cell()

    def tuple_entry(es):
        # vm_stk_tuple#07 len:(## 16) data:(VmTuple len); VmTuple (n + 1): head:(VmTupleRef n) tail:^VmStackValue
        b = Builder().uint(7, 8).uint(len(es), 16)

        def body(b, es):
            if not es:
                return
            if len(es) == 2:
                b.add_ref(es[0])
            elif len(es) > 2:
                h = Builder()
                body(h, es[:-1])
                b.add_ref(h.cell())
            b.add_ref(es[-1])
        body(b, es)
        return b.cell()

    def block(b):
        return tuple_entry([int_entry(b[0]), int_entry(b[1] % MAX_U64), int_entry(b[2]),
                            int_entry(int.from_bytes(b[3], "big")), int_entry(int.from_bytes(b[4], "big"))])
    parts = [tuple_entry([block(b) for b in last]), block(key)]
    if hundreds is not None:
        parts.append(tuple_entry([block(b) for b in hundreds]))
    return tuple_entry(parts)


def config_param(root, i):
    s = dict_get(root, 32, i)
    return s.next_ref() if s else None


def global_version(root):
    p = config_param(root, 8)
    if p is None:
        return 0, 0
    s = p.slice()
    s.uint(8)
    return s.uint(32), s.uint(64)


def _currencies(s):
    g = s.grams()
    e = s.maybe_ref()
    return "%d%s" % (g, "+" + e.hash().hex()[:8] if e else "")


def describe(cell):
    """The fields of a transaction by name (block.tlb `Transaction`, `TransactionDescr`), to say where two differ."""
    t = Transaction(cell)
    d = {"lt": t.lt, "prev_hash": t.prev_hash.hex(), "prev_lt": t.prev_lt, "now": t.now, "out_count": t.out_count,
         "orig_status": t.orig_status, "end_status": t.end_status, "old_hash": t.old_hash.hex(),
         "new_hash": t.new_hash.hex(), "in_msg": t.in_msg.hash().hex() if t.in_msg else None, "kind": t.kind}
    s = cell.slice()
    s.uint(4 + 256 + 64 + 256 + 64 + 32 + 15 + 2 + 2)
    s.next_ref()
    d["total_fees"] = _currencies(s)
    msgs = cell.refs[0].slice()
    msgs.maybe_ref()
    for k, v in dict_items(msgs.maybe_ref(), 15):
        d["out%d" % k] = v.next_ref().hash().hex()
    s = t.descr.slice()

    def change():
        return s.uint(1) and 2 + s.uint(1)

    def storage(p):
        d[p + "fees"] = s.grams()
        d[p + "due"] = s.grams() if s.uint(1) else None
        d[p + "status"] = change()
    if t.kind == "ord":
        s.uint(4)
        d["credit_first"] = s.uint(1)
        if s.uint(1):
            storage("storage.")
        if s.uint(1):
            d["credit.due"] = s.grams() if s.uint(1) else None
            d["credit"] = _currencies(s)
    elif t.kind in ("tick", "tock"):
        s.uint(4)
        storage("storage.")
    else:
        return d
    if s.uint(1):
        d["compute.success"], d["compute.msg_state"], d["compute.activated"] = s.uint(1), s.uint(1), s.uint(1)
        d["compute.fees"] = s.grams()
        c = s.next_ref().slice()

        def var(k):
            return c.uint(8 * c.uint(k))
        d["compute.gas_used"], d["compute.gas_limit"] = var(3), var(3)
        d["compute.gas_credit"] = var(2) if c.uint(1) else None
        d["compute.mode"], d["compute.exit_code"] = c.sint(8), c.sint(32)
        d["compute.exit_arg"] = c.sint(32) if c.uint(1) else None
        d["compute.steps"], d["compute.init"], d["compute.final"] = c.uint(32), c.bytes(32).hex(), c.bytes(32).hex()
    else:
        x = s.uint(2)
        d["compute.skipped"] = x if x < 3 else 3 + s.uint(1)
    if s.uint(1):
        a = s
        s = s.next_ref().slice()
        d["action.success"], d["action.valid"], d["action.no_funds"] = s.uint(1), s.uint(1), s.uint(1)
        d["action.status"] = change()
        d["action.fwd_fees"] = s.grams() if s.uint(1) else None
        d["action.fees"] = s.grams() if s.uint(1) else None
        d["action.code"] = s.sint(32)
        d["action.arg"] = s.sint(32) if s.uint(1) else None
        d["action.total"], d["action.special"], d["action.skipped"], d["action.messages"] = (s.uint(16) for _ in range(4))
        d["action.list"] = s.bytes(32).hex()
        d["action.cells"], d["action.bits"] = s.uint(8 * s.uint(3)), s.uint(8 * s.uint(3))
        s = a
    d["aborted"] = s.uint(1)
    if t.kind == "ord":
        if s.uint(1):
            if s.uint(1):
                d["bounce"] = "ok"
                d["bounce.cells"], d["bounce.bits"] = s.uint(8 * s.uint(3)), s.uint(8 * s.uint(3))
                d["bounce.fees"], d["bounce.fwd"] = s.grams(), s.grams()
            elif s.uint(1):
                d["bounce"] = "no funds"
                d["bounce.cells"], d["bounce.bits"] = s.uint(8 * s.uint(3)), s.uint(8 * s.uint(3))
                d["bounce.fwd"] = s.grams()
            else:
                d["bounce"] = "negative"
    d["destroyed"] = s.uint(1)
    return d


def differences(a, b):
    """{field: (a, b)} of two transactions."""
    x, y = describe(a), describe(b)
    return {k: (x.get(k), y.get(k)) for k in list(x) + [k for k in y if k not in x] if x.get(k) != y.get(k)}

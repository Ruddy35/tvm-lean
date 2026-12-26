"""The trees of `#contract_map_json` (TvmLean/Proofs/Check/MapReport.lean) in words, English and Russian: names of
fields, terms, conditions, actions. A reading of the map, no proof."""
from __future__ import annotations

import json
import re

LANG = "en"


def T(en: str, ru: str) -> str:
    return ru if LANG == "ru" else en


# ---- known numbers: hints, no facts of the code ----------------------------------------------------

# op codes: the standard's name, and its fields in order: (name, width or kind)
A, C, Q = "addr", "coins", ("query_id", 64)
OPS = {
    0x0f8a7ea5: ("transfer", "TEP-74", [Q, ("amount", C), ("destination", A), ("response_destination", A), ("custom_payload", 1),
                                        ("forward_ton_amount", C)]),
    0x178d4519: ("internal_transfer", "TEP-74", [Q, ("amount", C), ("from", A), ("response_address", A), ("forward_ton_amount", C)]),
    0x7362d09c: ("transfer_notification", "TEP-74", [Q, ("amount", C), ("sender", A)]),
    0xd53276db: ("excesses", "TEP-74", [Q]),
    0x595f07bc: ("burn", "TEP-74", [Q, ("amount", C), ("response_destination", A), ("custom_payload", 1)]),
    0x7bdd97de: ("burn_notification", "TEP-74", [Q, ("amount", C), ("sender", A), ("response_destination", A)]),
    0x2c76b973: ("provide_wallet_address", "TEP-89", [Q, ("owner_address", A), ("include_address", 1)]),
    0xd1735400: ("take_wallet_address", "TEP-89", [Q, ("wallet_address", A)]),
    0x5fcc3d14: ("transfer", "TEP-62", [Q, ("new_owner", A), ("response_destination", A), ("custom_payload", 1), ("forward_amount", C)]),
    0x05138d91: ("ownership_assigned", "TEP-62", [Q, ("prev_owner", A)]),
    0x2fcb26a2: ("get_static_data", "TEP-62", [Q]),
    0x8b771735: ("report_static_data", "TEP-62", [Q, ("index", 256), ("collection", A)]),
    0x693d3950: ("get_royalty_params", "TEP-66", [Q]),
    0xa8cb00ad: ("report_royalty_params", "TEP-66", [Q]),
    0x706c7567: ("plugin payment request", "wallet v4", [Q]),
    0x64737472: ("remove plugin", "wallet v4", [Q]),
    0x6578746e: ("extension action", "wallet v5", [Q]),
    0x73696e74: ("signed action, internal", "wallet v5", []),
    0x7369676e: ("signed action, external", "wallet v5", []),
}

EXIT = {
    0: ("normal end", "нормальное завершение"), 1: ("normal end", "нормальное завершение"),
    2: ("too few values on the stack", "не хватило значений на стеке"),
    4: ("a number out of 257 bits, or a division by zero", "переполнение числа или деление на ноль"),
    5: ("a number out of the range of its field", "число не помещается в поле"),
    6: ("no such instruction", "нет такой инструкции"), 7: ("a value of another type", "значение не того типа"),
    8: ("a cell overflow: too much written", "переполнение ячейки при записи"),
    9: ("a cell underflow: the data or the message is too short", "данные или сообщение короче, чем читает код"),
    10: ("a dictionary error", "ошибка словаря"), 13: ("out of gas", "кончился газ"),
    14: ("out of gas", "кончился газ"),
}
EXIT_HINTS = {
    11: ("the usual code of \"no such method\"", "обычно «нет такого метода»"),
    33: ("wallets: a wrong seqno", "в кошельках: неверный seqno"), 34: ("wallets: a wrong wallet id, or the signature", "в кошельках: чужой wallet id или подпись"),
    35: ("wallets: the signature, or expired", "в кошельках: подпись или срок"),
    36: ("wallets: expired", "в кошельках: истёк срок"),
    73: ("jettons: the sender is not the owner", "в жетонах: отправитель не владелец"),
    74: ("jettons: the sender is not the minter", "в жетонах: отправитель не минтер"),
    401: ("often \"no right\"", "часто «нет прав»"),
    0xffff: ("the usual code of \"unknown op\"", "обычно «неизвестный код операции»"),
    706: ("jettons: not enough jettons", "в жетонах: не хватает жетонов"), 707: ("jettons: the sender is not a jetton wallet", "в жетонах: отправитель не кошелёк жетона"),
    705: ("jettons: the sender is not the owner", "в жетонах: отправитель не владелец"),
    709: ("jettons: not enough TON attached", "в жетонах: мало приложенных TON"),
}

PARAMS = ["magic", "actions", "msgs_sent", "now", "block_lt", "lt", "rand_seed", "balance", "my_address", "config",
          "my_code", "incoming_value", "storage_fees", "prev_blocks", "unpacked_config", "due_payment", "precompiled_gas", "in_msg"]
INMSG = ["msg.bounce", "bounced", "sender", "msg.fwd_fee", "msg.lt", "msg.utime", "msg.orig_value", "msg.value",
         "msg.value_extra", "msg.state_init"]


# ---- trees -----------------------------------------------------------------------------------------

def tag(t):
    return t[0] if isinstance(t, list) and t and isinstance(t[0], str) else None


def walk(t):
    """Every tree in the tree `t`, itself first."""
    if isinstance(t, list):
        yield t
        for x in t:
            yield from walk(x)
    elif isinstance(t, dict):
        for x in t.values():
            yield from walk(x)


def key(t):
    return json.dumps(t, sort_keys=True)


def num(t):
    """The number a tree is, if it is one."""
    if tag(t) == "n":
        return int(t[1])
    if tag(t) == "lit":
        return int(t[1], 2) if t[1] else 0
    return None


FLAGS = ["f", "msg", "0", "u", 4]
SENDER = ["sender"]
BOUNCED = ["bounced"]


def simplify(t):
    """The tree with what has a name of its own under it: the sender, the flag of a bounced message."""
    if not isinstance(t, list):
        return t
    t = [simplify(x) for x in t]
    if t[:1] == ["f"] and t[1] == "msg" and t[2] == "4" and t[3] in ("std", "addr"):
        return SENDER
    if t[:1] == ["slice"] and t[1] == "msg" and t[2] == "4":
        return SENDER
    if t == ["inmsg", 2]:
        return SENDER
    if t == ["inmsg", 1]:
        return BOUNCED
    if t[:1] in (["%"], ["app"]) and t[1:] in ([FLAGS, ["n", 2]], ["land", FLAGS, ["n", 1]]):
        return BOUNCED
    if t[:1] == ["f"] and str(t[3]).startswith("="):
        return ["lit", t[3][1:]]
    if t[:1] == ["ref"] and tag(t[1]) == "c" and tag(t[2]) == "n":
        return ["c", "%s^%s" % (t[1][1], t[2][1])]
    if t[:1] == ["read"]:
        if t[2] == ["app", "bitsRemaining", t[1]]:
            return t[1]
        if tag(t[1]) == "slice" and isinstance(t[1][1], str) and isinstance(t[2], int):
            return simplify(["f", t[1][1], t[1][2], "u", t[2]])
    # what is before the body in its cell: positions count from its start
    if t == ["size", ["v", "before"]]:
        return ["n", 0]
    if t[:1] == ["+"] and len(t) == 3:
        a, b = (t[1], t[2]) if tag(t[2]) == "n" else (t[2], t[1])
        if tag(b) == "n" and isinstance(b[1], int):
            if b[1] == 0:
                return a
            if tag(a) == "n" and isinstance(a[1], int):
                return ["n", a[1] + b[1]]
            if tag(a) == "+" and tag(a[2]) == "n" and isinstance(a[2][1], int):
                return ["+", a[1], ["n", a[2][1] + b[1]]]
            return ["+", a, b]
    # `x * a / 2 ^ n` by a shift that rounds down
    if t[:2] == ["app", "rshiftPow2Round"] and len(t) == 5 and num(t[3]) is not None and num(t[4]) == -1:
        return ["/", t[2], ["n", 2 ** num(t[3])]]
    # an address written out: `addr_std$10`, no anycast, a workchain, an account
    if t[:1] == ["bits-of"] and len(t) in (3, 4):
        s = [x for x in t[1:]]
        lits = "".join(x[1][1] for x in s[:-1] if isinstance(x, list) and len(x) == 2 and tag(x[1]) == "lit")
        if len(lits) == 11 and lits[:3] == "100" and s[-1][0] == 256:
            wc = int(lits[3:], 2)
            return ["addrof", wc - 256 if wc > 127 else wc, s[-1][1]]
    if t[:1] == ["bits-of"] and len(t) == 2 and isinstance(t[1], list) and len(t[1]) == 2:
        return t[1][1]
    if t[:1] == ["cell"] and len(t[1]) == 1 and tag(t[1][0][1]) == "f" and t[1][0][1][3] == "rest" and not [
            r for r in t[2] if tag(r) != "refs"]:
        f = t[1][0][1]
        return ["slice", f[1], f[2], 0]
    return t


NEG = {"=": "≠", "≠": "=", "<": "≥", "≥": "<", "≤": ">", ">": "≤", "sig": "nosig", "std": "nostd", "anyaddr": "noaddr",
       "fits": "nofit", "room": "noroom", "nobits": "hasbits", "norefs": "hasrefs", "havebits": "lackbits",
       "haverefs": "lackrefs", "true": "false", "false": "true", "width": "nowidth", "nota": "isa",
       "reach": "noreach", "c7": "noc7", "special": "ordinary", "isbounced": "notbounced"}
NEG.update({v: k for k, v in list(NEG.items())})


def norm(c, neg=False):
    """A condition with its negations inside."""
    k = tag(c)
    if k == "not":
        return norm(c[1], not neg)
    if k in ("and", "or"):
        parts = []
        op = k if not neg else ("or" if k == "and" else "and")
        for x in c[1:]:
            x = norm(x, neg)
            parts += x[1:] if tag(x) == op else [x]
        # `0 ≤ x ∧ x < 2 ^ k`: the number fits
        if len(parts) == 2:
            a, b = parts
            if len(a) == 3 and len(b) == 3 and a[1] == b[1] and num(a[2]) is not None and num(b[2]) is not None:
                if op == "and" and a[0] == "≥" and b[0] == "<":
                    return ["fits", b[1], [num(a[2]), num(b[2])]]
                if op == "or" and a[0] == "<" and b[0] == "≥":
                    return ["nofit", b[1], [num(a[2]), num(b[2])]]
        return [op] + parts
    if k in ("=", "<", "≤", "≥", ">", "≠") and num(c[1]) is not None and num(c[2]) is None:
        c = [{"<": ">", ">": "<", "≤": "≥", "≥": "≤"}.get(k, k), c[2], c[1]] + c[3:]
        k = c[0]
    if k in NEG and neg:
        c = [NEG[k]] + c[1:]
    elif neg:
        return ["not", c]
    # over the integers: `x > -1` is `x ≥ 0`
    if c[0] in (">", "≤") and num(c[2]) == -1:
        c = ["≥" if c[0] == ">" else "<", c[1], ["n", 0]]
    # the size of what is left of a cell
    if c[0] in (">", "≤", "=", "≠") and num(c[2]) == 0 and tag(c[1]) == "size" and tag(c[1][1]) == "f" and c[1][1][3] == "rest":
        return ["hasbits" if c[0] in (">", "≠") else "nobits", ["slice", c[1][1][1], c[1][1][2], 0]]
    # `(if p then -1 else 0) ≠ 0` and the like
    if c[0] in ("=", "≠") and len(c) == 3:
        for a, b in ((c[1], c[2]), (c[2], c[1])):
            if tag(a) == "if" and num(b) is not None and num(a[2]) is not None and num(a[3]) is not None and num(a[2]) != num(a[3]):
                if num(b) in (num(a[2]), num(a[3])):
                    return norm(a[1], (num(b) == num(a[3])) != (c[0] == "≠"))
        # the first bits of a standard address
        if tag(c[1]) == "f" and c[1][4] == 3 and c[2] == ["lit", "100"]:
            return ["std" if c[0] == "=" else "nostd", ["slice", c[1][1], c[1][2], 0]]
        if c[1] == BOUNCED and num(c[2]) is not None:
            return [("isbounced" if (num(c[2]) != 0) == (c[0] == "=") else "notbounced")]
    return c


def about(c, f) -> bool:
    return any(f(x) for x in walk(c))


def cell_of(t):
    return t[1] if tag(t) in ("f", "slice") and isinstance(t[1], str) else None


def classify(c):
    """What a condition is about; `size`, `limit`, `env`, `width`: a run needs it to get through, a reader does not."""
    k = c[0]
    if k in ("and", "or"):
        cs = {classify(x) for x in c[1:]}
        if len(cs) == 1:
            return cs.pop()
    if k in ("sig", "nosig") or about(c, lambda x: x[0:1] in (["sig"], ["nosig"])):
        return "signature"
    if k in ("fits", "nofit", "room", "noroom"):
        return "limit"
    if k in ("width", "nowidth", "true", "false") or k in ("<", "≥") and (
            tag(c[1]) in ("len", "addrpart") or tag(c[1]) == "f" and c[1][3] == "coins" and (tag(c[2]) == "^" or num(c[2]) == 2 ** 120)):
        return "width"
    if k in ("special", "ordinary") and c[1] not in (["c", "msg"], ["c", "data"]):
        return "size" if k == "ordinary" else "body"
    if k in ("nota", "isa", "c7", "noc7", "special", "ordinary") or about(c, lambda x: x == ["params"] or tag(x) == "inmsgs"):
        return "env"
    if k == "=" and tag(c[2]) == "app" and c[2][1] in ("nan", "null", "nullCell", "cont"):
        return "env"
    if k == "found":
        return "found"
    if k in ("nobits", "hasbits", "norefs", "hasrefs"):
        return "end"
    if k in ("reach", "noreach", "havebits", "lackbits", "haverefs", "lackrefs", "std", "nostd", "anyaddr", "noaddr"):
        return "size"
    if k in ("isbounced", "notbounced"):
        return "bounced"
    if k in ("≤", "<", "≥", ">", "=", "≠") and about(c, lambda x: tag(x) in ("size", "refcount")):
        return "size"
    if k in ("<", "≤", "≥", ">") and tag(c[1]) == "f" and num(c[2]) is not None and isinstance(c[1][4], int):
        if num(c[2]) >= 2 ** c[1][4] or c[1][3] == "i" and abs(num(c[2])) == 2 ** (c[1][4] - 1):
            return "width"
    if k in ("<", "≥") and tag(c[1]) == "hash" and num(c[2]) == 2 ** 256:
        return "width"
    if about(c, lambda x: x == SENDER):
        return "sender"
    if about(c, lambda x: x == ["param", 3]):
        return "time"
    if about(c, lambda x: x == ["v", "gv"]):
        return "version"
    if k in ("=", "≠") and any(tag(x) == "f" and x[1] == "body" and x[2] == "0" for x in c[1:3]) and any(num(x) is not None for x in c[1:3]):
        return "op"
    if about(c, lambda x: tag(x) in ("f", "c", "slice") and str(x[1]).startswith("data")):
        return "data"
    if about(c, lambda x: x[0:1] == ["hash"]) and k in ("<", "≥"):
        return "limit"
    if about(c, lambda x: tag(x) in ("f", "c", "slice")):
        return "body"
    if about(c, lambda x: tag(x) in ("param", "inmsg") or x in (["v", "val"], ["v", "bal"])):
        return "money"
    return "other"


QUIET = {"size", "limit", "env", "width", "version"}


# ---- names of fields -------------------------------------------------------------------------------

def off_key(off):
    return [int(x) for x in str(off).split("~")]


KIND_RANK = {"std": 6, "coins": 5, "addr": 4, "u": 3, "i": 3, "dict": 3, "bit": 2, "raw": 1, "rest": 0}


class Names:
    """The names of the fields of cells, by the layouts of the paths."""

    def __init__(self):
        self.fields = {}  # cell -> offset -> (kind, length)
        self.given = {}   # (cell, offset) -> name
        self.args = {}    # offset of the body -> name, of the path at hand
        self.header = {}  # offset of the message -> name, of the path at hand
        self.data = []    # the fields of the data in order: (cell, offset, kind, length)

    def see(self, layout):
        d = self.fields.setdefault(layout["cell"], {})
        for off, kind, ln in layout["fields"]:
            old = d.get(off)
            if old is None or KIND_RANK.get(kind, 0) > KIND_RANK.get(old[0], 0):
                d[off] = (kind, ln)

    def finish(self):
        """Names for the fields of the data: `field0`, ..., of the cells in it `ref0.field0`, ..."""
        for cell in sorted(self.fields, key=lambda c: (c.count("^"), c)):
            if not (cell == "data" or cell.startswith("data^")):
                continue
            pre = "" if cell == "data" else cell_name(cell)[5:] + "."
            i = 0
            for off in sorted(self.fields[cell], key=off_key):
                kind, ln = self.fields[cell][off]
                if kind == "rest" or kind.startswith("="):
                    continue
                self.given.setdefault((cell, off), "%sfield%d" % (pre, i))
                self.data.append((cell, off, kind, ln))
                i += 1

    def field(self, cell, off):
        # (an offset after fields whose size is not known is an expression: such a field has no name)
        if not isinstance(cell, str) or not isinstance(off, str):
            return None
        if cell == "body" and off in self.args:
            return "msg." + self.args[off]
        if cell == "msg" and off in self.header:
            return "msg." + self.header[off]
        if (cell, off) in self.given:
            return self.given[(cell, off)]
        if cell == "body" and off == "0":
            return "op"
        return None


NAMES = Names()


def cell_name(cell):
    """`data^0^1` as `data.ref0.ref1`, `body` as `msg.body`."""
    base, *refs = str(cell).split("^")
    base = base.split(".")[-1]  # (`body.value1`: a value of a dictionary, by its number)
    return ".".join([{"body": "msg.body"}.get(base, base)] + ["ref" + r for r in refs])


def kind_words(kind, ln):
    n = "" if ln is None else str(ln)
    if kind == "u":
        return T("a number, %s bits", "число, %s бит") % n if ln != 1 else T("a flag, 1 bit", "флаг, 1 бит")
    if kind == "i":
        return T("a signed number, %s bits", "число со знаком, %s бит") % n if ln != 1 else T("a flag, 1 bit", "флаг, 1 бит")
    return {"coins": T("an amount", "сумма"), "std": T("an address", "адрес"), "addr": T("an address of any form", "адрес любого вида"),
            "dict": T("a dictionary or an optional cell", "словарь или необязательная ячейка"), "bit": T("a flag, 1 bit", "флаг, 1 бит"),
            "raw": T("%s bits as they are", "%s бит как есть") % n, "rest": T("the rest", "остаток")}.get(kind, kind)


# ---- terms -----------------------------------------------------------------------------------------

def num_text(n):
    n = int(n)
    if n >= 65536 and n & (n - 1) == 0:
        return "2^%d" % (n.bit_length() - 1)
    if n >= 0x1000000 and n % 1000:
        return hex(n)
    return str(n)


def bits_text(b):
    if len(b) % 4 == 0 and len(b) >= 8:
        return "0x%0*x" % (len(b) // 4, int(b, 2))
    return "b{%s}" % b


def is_money(t):
    """Whether a sum has the balance or the value of the message in it: its numbers are nanotons."""
    return about(t, lambda x: x in (["v", "bal"], ["v", "val"], ["param", 7], ["param", 11]) or tag(x) == "f" and x[1] == "msg" and x[3] == "coins")


def amount_text(n):
    """`0.05 TON` for 50000000 nanotons."""
    return ("%.9f" % (n / 1e9)).rstrip("0").rstrip(".") + " TON"


MONEY = [False]


OPS_SIGN = {"+": "+", "-": "−", "*": "·", "/": "/", "%": "mod", "^": "^"}


def slice_text(cell, off, ref=0):
    c = cell_name(cell) if isinstance(cell, str) else expr(cell)
    if off == "0" and not ref:
        return c
    if isinstance(cell, str) and isinstance(off, str) and NAMES.field(cell, off):
        return "%s from %s on" % (c, NAMES.field(cell, off)) if LANG == "en" else "%s начиная с %s" % (c, NAMES.field(cell, off))
    return "%s[%s:]" % (c, off if isinstance(off, str) else expr(off))


def expr(t, atom=False):
    """A term as text."""
    if not isinstance(t, list):
        return str(t)
    k = t[0] if t else ""
    if k == "n":
        n = int(t[1])
        return amount_text(n) if MONEY[0] and n >= 10 ** 5 and n % 10 ** 4 == 0 else num_text(n)
    if k == "lit":
        return bits_text(t[1])
    if k == "f":
        nm = NAMES.field(t[1], t[2])
        if nm:
            return nm
        if t[3] == "rest":
            return slice_text(t[1], t[2])
        cell, off, ln = (x if isinstance(x, str) else expr(x) for x in (cell_name(t[1]), t[2], str(t[4]) if t[4] is None or isinstance(t[4], int) else t[4]))
        return "%s[%s:%s]" % (cell, off, (" " + t[3]) if t[4] is None else "+%s" % ln)
    if k == "sender":
        return "sender"
    if k == "bounced":
        return "bounced"
    if k == "v":
        return {"val": "msg.value", "bal": "balance"}.get(t[1], t[1])
    if k == "param":
        return PARAMS[t[1]] if isinstance(t[1], int) and t[1] < len(PARAMS) else "params[%s]" % t[1]
    if k == "inmsg":
        return INMSG[t[1]] if isinstance(t[1], int) and t[1] < len(INMSG) else "in_msg[%s]" % t[1]
    if k in OPS_SIGN and len(t) == 3:
        old, MONEY[0] = MONEY[0], MONEY[0] or k in ("+", "-") and is_money(t)
        s = "%s %s %s" % (expr(t[1], k != "+" or tag(t[1]) != "+"), OPS_SIGN[k], expr(t[2], True))
        MONEY[0] = old
        return "(%s)" % s if atom else s
    if k == "neg":
        return "−" + expr(t[1], True)
    if k in ("signed", "some"):
        return expr(t[1], atom)
    if k == "none":
        return T("nothing", "ничего")
    if k == "c":
        return cell_name(t[1])
    if k == "slice":
        return slice_text(*t[1:4])
    if k == "ref":
        return ("%s.ref%s" if num(t[2]) is not None else "%s.ref[%s]") % (expr(t[1]), expr(t[2]))
    if k == "refs":
        return "refs(%s)" % expr(t[1])
    if k == "cell":
        # a `StateInit` with a code and data and nothing else: a contract
        if "".join(s[1][1] for s in t[1] if tag(s[1]) == "lit") == "00110" and len(t[1]) == sum(tag(s[1]) == "lit" for s in t[1]) and len(t[2]) == 2:
            return T("contract(code %s, data %s)", "контракт(код %s, данные %s)") % (expr(t[2][0]), expr(t[2][1]))
        return "cell(%s)" % ", ".join(cell_parts(t))
    if k == "bits-of":
        return ", ".join(expr(x[1]) for x in t[1:])
    if k == "between":
        return "%s … %s" % (expr(t[1]), expr(t[2]))
    if k == "read":
        if tag(t[1]) == "slice" and not isinstance(t[1][2], str):
            return "%s[%s: +%s]" % (expr(["c", t[1][1]]) if isinstance(t[1][1], str) else expr(t[1][1]), expr(t[1][2]), expr(t[2]))
        return "%s[+%s]" % (expr(t[1]), expr(t[2]))
    if k == "at":
        return "%s[%s]" % (expr(t[1], True), expr(t[2]))
    if k == "if":
        return "(%s ? %s : %s)" % (cond(norm(t[1])), expr(t[2]), expr(t[3]))
    if k == "addrpart":
        return expr(t[1])
    if k == "addrof":
        return "address(%s, %s)" % (t[1], expr(t[2]))
    if k in ("hash", "size", "refcount", "len", "workchain", "account", "min", "max"):
        return "%s(%s)" % ({"refcount": "refs", "len": "bytes"}.get(k, k), ", ".join(expr(x) for x in t[1:]))
    if k == "app":
        nm = {"land": "and", "lor": "or", "xor": "xor"}.get(t[1], t[1])
        return "%s(%s)" % (nm, ", ".join(expr(x) for x in t[2:]))
    if k == "lean":
        return t[1]
    return " ".join(expr(x) for x in t)


def seg_text(s):
    ln, t = s
    if ln == "coins":
        return "coins %s" % expr(t)
    if tag(t) in ("f", "lit", "sender", "slice", "c") or ln is None:
        return expr(t)
    return "%s:%s" % (expr(t, True), ln if isinstance(ln, (int, str)) else "(%s)" % expr(ln))


def cell_parts(t):
    # (an address has no references: those of its slice say nothing)
    refs = [r for r in t[2] if not (tag(r) == "refs" and (r[1] in (SENDER, ["param", 8]) or tag(r[1]) == "f" and r[1][3] in ("addr", "std")))]
    return [seg_text(s) for s in t[1]] + ["^" + expr(r) if tag(r) != "refs" else expr(r) for r in refs]


# ---- conditions ------------------------------------------------------------------------------------

def cond(c):
    """A condition as text."""
    k = c[0]
    if k in ("=", "≠", "<", "≤", ">", "≥"):
        a, b = c[1], c[2]
        if num(a) is not None and num(b) is None:
            a, b, k = b, a, {"<": ">", ">": "<", "≤": "≥", "≥": "≤"}.get(k, k)
        if tag(a) == "f" and a[1] == "body" and a[2] == "0" and num(b) is not None and k in ("=", "≠"):
            return "op %s %s" % (k, op_number(num(b), a[4]))
        if (tag(a) == "addrpart" and num(b) == 0 or tag(b) == "none") and k in ("=", "≠"):
            return T("%s is empty", "%s пусто") % expr(a) if k == "=" else T("%s is given", "%s указан") % expr(a)
        if tag(b) == "size" and k in (">", "≤"):
            return T("%s is too short", "%s: слишком коротко") % expr(b[1]) if k == ">" else T("%s is long enough", "%s: длины хватает") % expr(b[1])
        MONEY[0] = is_money(c)
        s = "%s %s %s" % (expr(a), k, expr(b))
        MONEY[0] = False
        return s
    if k in ("and", "or"):
        w = T(" and ", " и ") if k == "and" else T(" or ", " или ")
        s = w.join(cond(x) for x in c[1:])
        return "(%s)" % s if k == "or" else s
    if k in ("sig", "nosig"):
        return T("%svalid signature `%s` of `%s` by the key `%s`" % ("" if k == "sig" else "no ", *map(expr, c[1:4])),
                 "%sверна подпись `%s` под `%s` ключом `%s`" % ("" if k == "sig" else "не", *(expr(x) for x in (c[2], c[1], c[3])))) \
            if LANG == "ru" else "%svalid signature `%s` of `%s` by the key `%s`" % ("" if k == "sig" else "no ", expr(c[2]), expr(c[1]), expr(c[3]))
    if k == "isbounced":
        return T("the message is a bounced one", "сообщение — возврат (bounced)")
    if k == "notbounced":
        return T("the message is not a bounced one", "сообщение — не возврат")
    if k in ("nobits", "hasbits", "norefs", "hasrefs"):
        what = {"nobits": T("no more bits", "больше нет бит"), "hasbits": T("more bits", "есть ещё биты"),
                "norefs": T("no more cells", "больше нет ячеек"), "hasrefs": T("more cells", "есть ещё ячейки")}[k]
        where = c[1]
        if k in ("nobits", "hasbits") and where[:2] == ["slice", "data"]:
            nm = NAMES.field("data", where[2])
            if where[2] == "0":
                return T("the data is empty", "данные пусты") if k == "nobits" else T("the data is not empty", "данные не пусты")
            if nm:
                return T("the data has %s `%s`" % ("no" if k == "nobits" else "a", nm), "в данных %s `%s`" % ("нет" if k == "nobits" else "есть", nm))
        if tag(where) == "slice" and where[1] == "body" and where[2] == "0":
            return {"nobits": T("the message has no body bits", "тело сообщения пустое"), "hasbits": T("the message has a body", "у сообщения есть тело"),
                    "norefs": T("the body has no cells", "в теле нет ячеек"), "hasrefs": T("the body has cells", "в теле есть ячейки")}[k]
        return "%s: %s" % (expr(where), what)
    if k in ("std", "nostd"):
        return T("%s %s a standard address" % (expr(c[1]), "is" if k == "std" else "is not"),
                 "%s — %sстандартный адрес" % (expr(c[1]), "" if k == "std" else "не "))
    if k in ("anyaddr", "noaddr"):
        return T("%s %s an address" % (expr(c[1]), "is" if k == "anyaddr" else "is not"),
                 "%s — %sадрес" % (expr(c[1]), "" if k == "anyaddr" else "не "))
    if k in ("fits", "nofit"):
        r = c[2]
        room = T("an amount", "сумму") if r == "coins" else T("an integer", "целое число") if r == [-2 ** 256, 2 ** 256] else \
            T("0…%s" % num_text(r[1]), "0…%s" % num_text(r[1])) if r[0] == 0 else "%s…%s" % (num_text(r[0]), num_text(r[1]))
        return T("%s %s %s" % (expr(c[1]), "fits" if k == "fits" else "does not fit", room),
                 "%s %s в %s" % (expr(c[1]), "помещается" if k == "fits" else "не помещается", room))
    if k in ("room", "noroom"):
        return T("a new cell %s" % ("fits" if k == "room" else "does not fit"), "новая ячейка %sпомещается" % ("" if k == "room" else "не "))
    if k in ("havebits", "lackbits", "haverefs", "lackrefs"):
        what = T("bits", "бит") if "bits" in k else T("cells", "ячеек")
        return T("%s has %s %s %s" % (expr(c[1]), "at least" if k[0] == "h" else "fewer than", expr(c[2]), what),
                 "в %s %s %s %s" % (expr(c[1]), "не меньше" if k[0] == "h" else "меньше", expr(c[2]), what))
    if k in ("nota", "isa"):
        return T("%s is %s%s" % (expr(c[1]), "not of the type " if k == "nota" else "of the type ", c[2]),
                 "%s %s типа %s" % (expr(c[1]), "не" if k == "nota" else "", c[2]))
    if k in ("reach", "noreach"):
        o = str(c[2]).split("~")
        n = (T("has at least %s bits", "не меньше %s бит") if k == "reach" else T("is shorter than %s bits", "меньше %s бит")) % o[0] \
            if len(o) == 1 and len(c) == 3 else T("is long enough", "длины хватает") if k == "reach" else T("is too short", "слишком коротко")
        return T("%s %s", "%s: %s") % (cell_name(c[1]), n)
    if k in ("special", "ordinary"):
        return T("%s is %s cell", "%s — %s ячейка") % (expr(c[1]), T("a special (library)", "особая (библиотечная)") if k == "special" else T("an ordinary", "обычная"))
    if k in ("c7", "noc7"):
        return T("`c7` is as the network gives it", "`c7` такой, как даёт сеть") if k == "c7" else T("`c7` of a shape the network never gives", "`c7` такого вида, какого сеть не даёт")
    if k == "not":
        return T("not (%s)", "не (%s)") % expr(c[1])
    if k == "true":
        return T("always", "всегда")
    if k == "found":
        return found_words(c)
    return expr(c)


def found_words(c):
    """What an instruction made of entries of the stack: a value of a dictionary, mostly (`["found", instruction, taken, left]`)."""
    name, args, out = c[1].split("(")[0].split(" ")[0], c[2], c[3]
    def q(t):
        # an address as a key: its workchain and account packed
        if about(t, lambda x: x[0:1] == ["account"]) and tag(t) in ("bits-of", "cell", "account"):
            return "`%s`" % expr(next(x for x in walk(t) if x[0:1] == ["account"])[1])
        return "`%s`" % expr(t)
    if name.startswith(("DICT", "PFXDICT")) and len(args) >= 2:
        d, rest = args[-2], args[:-2]
        kind = re.sub(r"^(PFX)?DICT[IU]?", "", name)
        none = len(out) <= 1 and not kind.startswith(("SET", "ADD", "REPLACE", "DEL")) or out and all(num(x) == 0 or tag(x) in ("null", "none") for x in out)
        if kind.startswith(("GETNEXT", "GETPREV")):
            after = T("after", "после") if "NEXT" in kind else T("before", "перед")
            if none:
                return T("the dictionary %s has nothing %s the key %s", "в словаре %s нет ничего %s ключа %s") % (q(d), after, q(rest[-1]))
            return T("%s is the value of the dictionary %s at its first key %s %s, and %s that key", "%s — значение словаря %s под первым ключом %s %s, %s — этот ключ") % (
                q(out[0]), q(d), after, q(rest[-1]), q(out[1]))
        if "MIN" in kind or "MAX" in kind:
            end = T("smallest", "наименьшим") if "MIN" in kind else T("largest", "наибольшим")
            if none:
                return T("the dictionary %s is empty", "словарь %s пуст") % q(d)
            v = out[-3] if len(out) >= 3 else out[0]
            s = T("%s is the value of the dictionary %s at its %s key %s", "%s — значение словаря %s под %s ключом %s") % (q(v), q(d), end, q(out[-2]))
            return s + (T(", %s that dictionary without it", ", %s — этот словарь без него") % q(out[0]) if "REM" in kind and len(out) >= 4 else "")
        if kind.startswith("GET"):
            if none:
                return T("the dictionary %s has no key %s", "в словаре %s нет ключа %s") % (q(d), q(rest[-1]))
            if about(rest[-1], lambda x: x == SENDER):
                return T("the dictionary %s has the key %s (%s its value)", "в словаре %s есть ключ %s (%s — его значение)") % (q(d), q(rest[-1]), q(out[0]))
            return T("%s is the value of the dictionary %s at the key %s", "%s — значение словаря %s по ключу %s") % (q(out[0]), q(d), q(rest[-1]))
        flag = num(out[-1]) if out else None
        if kind.startswith(("SET", "ADD", "REPLACE")) and len(rest) >= 2:
            d2 = q(out[0]) if tag(out[0]) not in ("null", "none") else T("the empty dictionary", "пустой словарь")
            s = T("%s is the dictionary %s with %s at the key %s", "%s — словарь %s, где записано %s под ключом %s") % (d2, q(d), q(rest[0]), q(rest[1]))
            if kind.startswith("ADD"):
                s += T(", which was not there", ", которого там не было") if flag == -1 else T(": but it was there, so nothing is written", ": но он там уже был, и ничего не записано") if flag == 0 else \
                    T(" if it was not there", ", если его там не было")
            elif kind.startswith("REPLACE"):
                s += T(", which was there", ", который там был") if flag == -1 else T(": but it was not there, so nothing is written", ": но его там не было, и ничего не записано") if flag == 0 else \
                    T(" if it was there", ", если он там был")
            return s
        if kind.startswith("DEL") and rest:
            s = T("%s is the dictionary %s without the key %s", "%s — словарь %s без ключа %s") % (q(out[0]), q(d), q(rest[-1])) if tag(out[0]) not in ("null", "none") else \
                T("the dictionary %s is empty without the key %s", "словарь %s без ключа %s пуст") % (q(d), q(rest[-1]))
            return s + (T(", which was there", ", который там был") if flag == -1 else T(", which was not there", ", которого там не было") if flag == 0 else "")
    if name in ("CTOS", "XCTOS") and args and out:
        return T("%s is what the cell %s holds, or the library it names", "%s — содержимое ячейки %s или библиотеки, которую она называет") % (q(out[0]), q(args[0]))
    return T("%s is what %s gives for %s", "%s — то, что %s даёт для %s") % (", ".join(map(q, out)), name, ", ".join(map(q, args)))


def op_number(n, width=32):
    if width == 32:
        return "0x%08x" % n if n > 0xffff else str(n)
    return str(n)

"""Cells and bags of cells, enough to read blocks, proofs and accounts and to write records: standard library
only. A cell keeps its bits as a big integer and its length; hashes are the four hashes of `DataCell`
(crypto/vm/cells/DataCell.cpp), so a Merkle proof is checked by the hash of its virtual root."""
import hashlib

ORDINARY, PRUNED, LIBRARY, MERKLE_PROOF, MERKLE_UPDATE = 0, 1, 2, 3, 4


class Cell:
    __slots__ = ("special", "data", "nbits", "refs", "kind", "_mask", "hashes", "depths")

    def __init__(self, data, nbits, refs, special=False):
        """`data`: the bytes of the bits, the last byte padded with zeros. The hashes are computed when asked for:
        most cells of a block are only passed by."""
        self.data, self.nbits, self.refs, self.special = data, nbits, refs, special
        self.kind = data[0] if special else ORDINARY
        self.hashes = None

    def _need(self):
        """The hashes of all cells below, then of this one (without recursion: a tree may be 1024 deep)."""
        stack = [self]
        while stack:
            c = stack[-1]
            if c.hashes is None:
                todo = [r for r in c.refs if r.hashes is None]
                if todo:
                    stack += todo
                    continue
                c._level()
                c._hash()
            stack.pop()

    @property
    def mask(self):
        if self.hashes is None:
            self._need()
        return self._mask

    def _level(self):
        refs, data = self.refs, self.data
        if self.kind == PRUNED:
            self._mask = data[1]
        elif self.kind in (MERKLE_PROOF, MERKLE_UPDATE):
            m = 0
            for r in refs:
                m |= r._mask
            self._mask = m >> 1
        elif self.kind == LIBRARY:
            self._mask = 0
        else:
            m = 0
            for r in refs:
                m |= r._mask
            self._mask = m

    def _aug(self):
        if self.nbits % 8 == 0:
            return self.data
        b = bytearray(self.data)
        b[-1] |= 0x80 >> (self.nbits % 8)
        return bytes(b)

    def _hash(self):
        merkle = 1 if self.kind in (MERKLE_PROOF, MERKLE_UPDATE) else 0
        d2 = self.nbits // 8 + (self.nbits + 7) // 8
        hashes, depths = [], []
        levels = [i for i in range(self._mask.bit_length() + 1) if i == 0 or self._mask >> (i - 1) & 1]
        if self.kind == PRUNED:
            n = len(levels) - 1
            for i in range(n):
                hashes.append(self.data[2 + 32 * i:34 + 32 * i])
                depths.append(int.from_bytes(self.data[2 + 32 * n + 2 * i:4 + 32 * n + 2 * i], "big"))
            h = hashlib.sha256(bytes([len(self.refs) + 8 + 32 * self._mask, d2]) + self._aug())
            hashes.append(h.digest())
            depths.append(0)
            self.hashes, self.depths = hashes, depths
            return
        prev = self._aug()
        for i in levels:
            m = self._mask & ((1 << i) - 1)
            buf = bytearray([len(self.refs) + 8 * self.special + 32 * m, d2])
            buf += prev
            depth = 0
            for r in self.refs:
                d = r.depth(i + merkle)
                depth = max(depth, d + 1)
                buf += d.to_bytes(2, "big")
            for r in self.refs:
                buf += r.hash(i + merkle)
            prev = hashlib.sha256(buf).digest()
            hashes.append(prev)
            depths.append(depth)
        self.hashes, self.depths = hashes, depths

    def _index(self, level):
        if self.hashes is None:
            self._need()
        return bin(self._mask & ((1 << level) - 1)).count("1")

    def hash(self, level=3):
        i = self._index(level)
        return self.hashes[i]

    def depth(self, level=3):
        i = self._index(level)
        return self.depths[i]

    def slice(self):
        return Slice(self)


def parse(boc):
    """The roots of a bag of cells."""
    if boc[:4] != b"\xb5\xee\x9c\x72":
        raise ValueError("not a bag of cells")
    f = boc[4]
    has_idx, size, off = f >> 7 & 1, f & 7, boc[5]
    p = 6

    def rd(n):
        nonlocal p
        p += n
        return int.from_bytes(boc[p - n:p], "big")
    cells, roots, _absent, total = rd(size), rd(size), rd(size), rd(off)
    root_idx = [rd(size) for _ in range(roots)]
    if has_idx:
        p += cells * off
    raw = []
    for _ in range(cells):
        d1, d2 = boc[p], boc[p + 1]
        p += 2
        nrefs = d1 & 7
        if d1 & 16:
            n = bin(d1 >> 5).count("1") + 1
            p += n * 34
        ln = (d2 + 1) // 2
        data = boc[p:p + ln]
        p += ln
        nbits = ln * 8
        if d2 & 1:
            last = data[-1]
            tz = (last & -last).bit_length()
            nbits -= tz
            data = data[:-1] + bytes([last & (last - 1)])
            if nbits % 8 == 0:
                data = data[:-1]
        refs = [int.from_bytes(boc[p + size * i:p + size * (i + 1)], "big") for i in range(nrefs)]
        p += size * nrefs
        raw.append((data, nbits, refs, bool(d1 & 8)))
    out = [None] * cells
    for i in range(cells - 1, -1, -1):
        data, nbits, refs, sp = raw[i]
        out[i] = Cell(data, nbits, [out[r] for r in refs], sp)
    return [out[i] for i in root_idx]


def serialize(root):
    """A bag of cells with one root, no index and no checksum; equal cells once."""
    order, seen = [], set()
    # reverse post-order: every cell before the cells it refers to
    stack = [(root, 0)]
    seen.add(root.hash())
    while stack:
        c, i = stack.pop()
        if i < len(c.refs):
            stack.append((c, i + 1))
            r = c.refs[i]
            if r.hash() not in seen:
                seen.add(r.hash())
                stack.append((r, 0))
        else:
            order.append(c)
    order.reverse()
    idx = {c.hash(): i for i, c in enumerate(order)}
    size = max(1, (len(order).bit_length() + 7) // 8)
    body = bytearray()
    for c in order:
        body += bytes([len(c.refs) + 8 * c.special + 32 * c.mask, c.nbits // 8 + (c.nbits + 7) // 8]) + c._aug()
        for r in c.refs:
            body += idx[r.hash()].to_bytes(size, "big")
    off = max(1, (len(body).bit_length() + 7) // 8)
    return (b"\xb5\xee\x9c\x72" + bytes([size, off]) + len(order).to_bytes(size, "big") + (1).to_bytes(size, "big")
            + (0).to_bytes(size, "big") + len(body).to_bytes(off, "big") + (0).to_bytes(size, "big") + bytes(body))


class Slice:
    __slots__ = ("cell", "v", "pos", "end", "ref")

    def __init__(self, cell):
        self.cell, self.pos, self.end, self.ref = cell, 0, cell.nbits, 0
        self.v = int.from_bytes(cell.data, "big")

    def left(self):
        return self.end - self.pos

    def refs_left(self):
        return len(self.cell.refs) - self.ref

    def peek(self, n):
        if n > self.end - self.pos:
            raise ValueError("cell underflow")
        total = len(self.cell.data) * 8
        return self.v >> (total - self.pos - n) & ((1 << n) - 1)

    def uint(self, n):
        x = self.peek(n)
        self.pos += n
        return x

    def sint(self, n):
        x = self.uint(n)
        return x - (1 << n) if n and x >> (n - 1) else x

    def bytes(self, n):
        return self.uint(8 * n).to_bytes(n, "big")

    def next_ref(self):
        r = self.cell.refs[self.ref]
        self.ref += 1
        return r

    def maybe_ref(self):
        return self.next_ref() if self.uint(1) else None

    def grams(self):
        return self.uint(8 * self.uint(4))

    def copy(self):
        s = Slice.__new__(Slice)
        s.cell, s.v, s.pos, s.end, s.ref = self.cell, self.v, self.pos, self.end, self.ref
        return s


class Builder:
    def __init__(self):
        self.v, self.n, self.refs = 0, 0, []

    def uint(self, x, n):
        if not 0 <= x < 1 << n:
            raise ValueError("range")
        self.v, self.n = self.v << n | x, self.n + n
        return self

    def sint(self, x, n):
        return self.uint(x & ((1 << n) - 1), n)

    def raw(self, b):
        return self.uint(int.from_bytes(b, "big"), 8 * len(b))

    def add_ref(self, c):
        self.refs.append(c)
        return self

    def maybe(self, c):
        self.uint(1 if c else 0, 1)
        return self.add_ref(c) if c else self

    def slice(self, s):
        n = s.left()
        self.uint(s.peek(n), n)
        self.refs += s.cell.refs[s.ref:]
        return self

    def cell(self, special=False):
        assert self.n <= 1023 and len(self.refs) <= 4
        ln = (self.n + 7) // 8
        return Cell((self.v << (8 * ln - self.n)).to_bytes(ln, "big"), self.n, self.refs, special)


def _label(s, m):
    """HmLabel ~l m: (length, value)."""
    k = m.bit_length()
    if not s.uint(1):
        n = 0
        while s.uint(1):
            n += 1
        return n, s.uint(n)
    if not s.uint(1):
        n = s.uint(k)
        return n, s.uint(n)
    b = s.uint(1)
    n = s.uint(k)
    return n, ((1 << n) - 1 if b else 0)


def dict_items(root, n, aug=None, skip_pruned=False):
    """The (key, value slice) pairs of a `Hashmap n X` (`root`: a cell, or a slice at the root's label), in key
    order. `aug`: how to skip the extra of an augmented
    dictionary (`HashmapAug`), which precedes each value."""
    out = []

    def go(c, m, key):
        if isinstance(c, Slice):
            s = c.copy()
        elif c.special:
            if skip_pruned:
                return
            raise ValueError("pruned branch in a dictionary")
        else:
            s = c.slice()
        ln, lab = _label(s, m)
        key = key << ln | lab
        m -= ln
        if m == 0:
            if aug:
                aug(s)
            out.append((key, s))
        else:
            left, right = s.next_ref(), s.next_ref()
            go(left, m - 1, key << 1)
            go(right, m - 1, key << 1 | 1)
    if root is not None:
        go(root, n, 0)
    return out


def dict_get(root, n, key):
    """The value slice at `key` of a `Hashmap n X` (after the extra, if augmented, comes the value), or None."""
    c, m = root, n
    while c is not None:
        if c.special:
            raise ValueError("pruned branch in a dictionary")
        s = c.slice()
        ln, lab = _label(s, m)
        if (key >> (m - ln)) & ((1 << ln) - 1) != lab:
            return None
        m -= ln
        if m == 0:
            return s
        m -= 1
        c = c.refs[key >> m & 1]
    return None


def dict_build(items, n):
    """A `Hashmap n X` root from {key: value cell or (function on Builder)}, with the canonical labels
    (`vm::dict::append_dict_label`)."""
    items = sorted(items.items())

    def label(b, ln, lab, m):
        k = m.bit_length()
        same = ln > 0 and lab in (0, (1 << ln) - 1)
        if same and ln > 1 and k < 2 * ln - 1:
            return b.uint(6 + (lab & 1), 3).uint(ln, k)
        if k < ln:
            return b.uint(2, 2).uint(ln, k).uint(lab, ln)
        return b.uint(0, 1).uint((1 << (ln + 1)) - 2, ln + 1).uint(lab, ln)

    def go(its, m):
        first, last = its[0][0], its[-1][0]
        ln = m - (first ^ last).bit_length()
        b = Builder()
        mask = (1 << m) - 1
        label(b, ln, (first & mask) >> (m - ln), m)
        if len(its) == 1:
            its[0][1](b)
            return b.cell()
        r = m - ln - 1
        left = [x for x in its if not x[0] >> r & 1]
        right = [x for x in its if x[0] >> r & 1]
        return b.add_ref(go(left, r)).add_ref(go(right, r)).cell()
    return go(items, n) if items else None

"""Messages that take the paths of a map, built out of the conditions of each path (the trees of
TvmLean/Proofs/Check/MapReport.lean): the fields of the data, of the message and of its body are drawn at random, the
equations of the path solved in turn (the sender is the owner, the op code, a signature made with a key drawn here), the
rest drawn again until every condition that can be computed holds. What comes out is a proposal:
`#contract_map_check` runs the model on it and says which path the run was on."""
from __future__ import annotations

import hashlib
import random

import words as w
from words import tag


class Unknown(Exception):
    """A term this module does not compute."""


# ---- cells ----------------------------------------------------------------------------------------------

class Cell:
    """An ordinary cell: its bits as a string of 0 and 1, its references."""

    def __init__(self, bits="", refs=()):
        self.bits, self.refs = bits, list(refs)
        if len(bits) > 1023 or len(self.refs) > 4:
            raise Unknown("a cell too large")
        self.depth = 1 + max(r.depth for r in self.refs) if self.refs else 0
        n = len(bits)
        padded = bits if n % 8 == 0 else bits + "1" + "0" * (7 - n % 8)
        self.data = bytes(int(padded[i:i + 8], 2) for i in range(0, len(padded), 8))
        self.head = bytes([len(self.refs), n // 8 * 2 + (n % 8 != 0)])
        self.hash = hashlib.sha256(self.head + self.data + b"".join(r.depth.to_bytes(2, "big") for r in self.refs)
                                   + b"".join(r.hash for r in self.refs)).digest()

    def boc(self) -> bytes:
        order, seen = [], {}

        def visit(c):
            if c.hash not in seen:
                seen[c.hash] = None
                for r in c.refs:
                    visit(r)
                order.append(c)
        visit(self)
        order.reverse()
        for i, c in enumerate(order):
            seen[c.hash] = i
        body = b"".join(c.head + c.data + b"".join(seen[r.hash].to_bytes(2, "big") for r in c.refs) for c in order)
        return bytes.fromhex("b5ee9c72") + bytes([2, 4]) + b"".join(n.to_bytes(2, "big") for n in (len(order), 1, 0)) + \
            len(body).to_bytes(4, "big") + (0).to_bytes(2, "big") + body


def num_bits(x, n):
    return format(x % (1 << n), "0%db" % n) if n else ""


def coins_bits(x):
    if x < 0 or x >= 1 << 120:
        raise Unknown("an amount")
    n = (x.bit_length() + 7) // 8
    return num_bits(n, 4) + num_bits(x, 8 * n)


# ---- signatures (Ed25519, RFC 8032) -----------------------------------------------------------------------

P = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
D = -121665 * pow(121666, P - 2, P) % P


def _add(a, b):
    x1, y1, z1, t1 = a
    x2, y2, z2, t2 = b
    e, f = (y1 - x1) * (y2 - x2) % P, (y1 + x1) * (y2 + x2) % P
    c, d = 2 * t1 * t2 * D % P, 2 * z1 * z2 % P
    g, h, i, j = f - e, d - c, d + c, f + e
    return g * h % P, i * j % P, h * i % P, g * j % P


def _mul(s, p):
    q = (0, 1, 1, 0)
    while s:
        if s & 1:
            q = _add(q, p)
        p, s = _add(p, p), s >> 1
    return q


_Y = 4 * pow(5, P - 2, P) % P


def _base():
    x2 = (_Y * _Y - 1) * pow(D * _Y * _Y + 1, P - 2, P) % P
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P:
        x = x * pow(2, (P - 1) // 4, P) % P
    x = x if x % 2 == 0 else P - x
    return x, _Y, 1, x * _Y % P


B = _base()


def _pack(p):
    z = pow(p[2], P - 2, P)
    return ((p[1] * z % P) | (p[0] * z % P & 1) << 255).to_bytes(32, "little")


class Key:
    def __init__(self, seed: bytes):
        h = hashlib.sha512(seed).digest()
        self.a = (int.from_bytes(h[:32], "little") & (1 << 254) - 8) | 1 << 254
        self.prefix, self.public = h[32:], _pack(_mul(self.a, B))

    def sign(self, m: bytes) -> bytes:
        r = int.from_bytes(hashlib.sha512(self.prefix + m).digest(), "little") % L
        rp = _pack(_mul(r, B))
        k = int.from_bytes(hashlib.sha512(rp + self.public + m).digest(), "little") % L
        return rp + ((r + k * self.a) % L).to_bytes(32, "little")


# ---- one path -----------------------------------------------------------------------------------------------

AMOUNTS = [0, 1, 10 ** 6, 10 ** 7, 3 * 10 ** 7, 6 * 10 ** 7, 10 ** 8, 10 ** 9, 5 * 10 ** 9]


class Try:
    """One draw of the values of a path: `layouts` its cells, `vars` what the variables of its loop are (trees)."""

    def __init__(self, rnd, layouts, trees, variables, external):
        self.rnd, self.vars, self.external = rnd, variables, external
        self.layouts, self.val, self.given = {}, {}, {}
        for l in layouts:
            old = self.layouts.get(l["cell"])
            if old is None or len(l["fields"]) > len(old):
                self.layouts[l["cell"]] = l["fields"]
        self.addrs = [self.addr() for _ in range(3)]
        for c, fs in self.layouts.items():
            for off, kind, ln in fs:
                self.val[(c, off)] = self.draw(kind, ln)
        self.nrefs = {}
        names = set()

        def see(t):
            for x in w.walk(t):
                if tag(x) in ("c", "f", "slice") and isinstance(x[1], str):
                    names.add(x[1])
                if tag(x) == "ref" and tag(x[1]) in ("c", "slice") and tag(x[2]) == "n":
                    names.add("%s^%d" % (x[1][1], x[2][1]))
                if x[:1] == ["haverefs"] and tag(x[1]) == "slice" and isinstance(x[1][1], str) and isinstance(x[1][3], int) and tag(x[2]) == "n":
                    names.add("%s^%d" % (x[1][1], x[1][3] + x[2][1] - 1))
        for t in trees:
            see(t)
        for n in list(names) + list(self.layouts):
            while "^" in n:
                p, i = n.rsplit("^", 1)
                self.nrefs[p] = max(self.nrefs.get(p, 0), int(i) + 1)
                n = p
        self.num = {"val": rnd.choice(AMOUNTS[3:]), "gv": 13}
        self.num["bal"] = self.num["val"] + rnd.choice(AMOUNTS)
        self.now = 1700000000 + rnd.randrange(10 ** 6)
        self.sender, self.me, self.bounced, self.bounce = rnd.choice(self.addrs), self.addr(), False, rnd.choice([2, 2, 0])
        self.fwd = rnd.choice([0, 400000])
        self.key, self.built, self.pos, self.vals_of = None, {}, {}, {}

    def addr(self):
        return "100" + "0" * 8 + num_bits(self.rnd.getrandbits(256), 256)

    def draw(self, kind, ln):
        r = self.rnd
        if kind in ("u", "i"):
            return r.choice([0, 1, r.getrandbits(max(1, ln or 1)) >> (kind == "i"), min((1 << (ln or 1)) - 1, 1700100000)]) if ln != 1 else r.choice([0, 1 if kind == "u" else -1])
        if kind == "coins":
            return r.choice(AMOUNTS)
        if kind == "std":
            return r.choice(self.addrs)
        if kind == "addr":
            return r.choice(self.addrs + ["00"])
        if kind == "raw":
            return num_bits(r.getrandbits(ln or 1), ln or 1)
        if kind in ("bit", "dict"):
            return r.choice("01")
        if kind.startswith("="):
            return kind[1:]
        return r.choice(["", "", "0", num_bits(r.getrandbits(40), 40)])  # the rest

    # -- cells

    def field_bits(self, kind, ln, v):
        if kind in ("u", "i"):
            return num_bits(v, ln)
        return coins_bits(v) if kind == "coins" else v

    def cell(self, name):
        if name == "msg":
            raise Unknown("the message as a cell")
        if name not in self.built:
            bits, self.pos[name] = "", {}
            fields = self.layouts.get(name, [])
            for off, kind, ln in fields:
                self.pos[name][off] = len(bits)
                bits += self.field_bits(kind, ln, self.val[(name, off)])
            if not fields and "^" in name:
                bits = self.vals_of.setdefault(name, num_bits(self.rnd.getrandbits(40), 40))
            n = self.nrefs.get(name, 0) + self.val.get((name, "refs"), 0)
            self.built[name] = Cell(bits, [self.cell("%s^%d" % (name, i)) for i in range(min(n, 4))])
        return self.built[name]

    def position(self, name, off):
        self.cell(name)
        if off in self.pos[name]:
            return self.pos[name][off]
        base, _, n = off.rpartition("~")
        best = [(int(o.rpartition("~")[2]), p) for o, p in self.pos[name].items() if o.rpartition("~")[0] == base and int(o.rpartition("~")[2]) <= int(n)]
        if not best:
            if not base:
                return int(n)
            raise Unknown("an offset")
        o, p = max(best)
        return p + int(n) - o

    # -- terms

    def get(self, f):
        c, off = f[1], f[2]
        if c == "msg":
            names = {"4": self.sender, "0": 4 | self.bounce | self.bounced, "4~0": self.me, "4~0~0": self.num["val"], "4~0~0~0": "0", "4~0~0~1": 0,
                     "4~0~0~1~0": self.fwd}
            if off in names:
                return names[off]
            raise Unknown("a field of the header")
        if (c, off) in self.val:
            return self.val[(c, off)]
        if isinstance(f[4], int):
            p = self.position(c, off)
            b = self.cell(c).bits[p:p + f[4]]
            return int(b, 2) if f[3] == "u" and len(b) == f[4] and b else b
        raise Unknown("a field")

    def ev(self, t):
        k = tag(t)
        if k == "n":
            return int(t[1])
        if k == "lit":
            return t[1]
        if k == "sender":
            return self.sender
        if k == "f":
            return self.get(t)
        if k == "v":
            if t[1] in self.num:
                return self.num[t[1]]
            if t[1] in self.vars:
                # (a variable of the loop is what it is entered with, said in the variables of the path)
                old = self.vars
                x, self.vars = old[t[1]], {}
                try:
                    return self.ev(x)
                finally:
                    self.vars = old
            raise Unknown(t[1])
        if k == "param":
            return {3: self.now, 4: 1000000, 5: 1000001, 8: self.me}[t[1]] if t[1] in (3, 4, 5, 8) else self.no()
        if k in ("+", "-", "*", "/", "%", "^", "min", "max"):
            a, b = self.ev(t[1]), self.ev(t[2])
            if not isinstance(a, int) or not isinstance(b, int) or k in "/%" and b == 0:
                raise Unknown(k)
            return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: a // b, "%": lambda: a % b, "^": lambda: a ** b,
                    "min": lambda: min(a, b), "max": lambda: max(a, b)}[k]()
        if k == "neg":
            return -self.ev(t[1])
        if k == "if":
            c = self.holds(t[1])
            return self.ev(t[2] if c else t[3]) if c is not None else self.no()
        if k == "len":
            return (self.ev(t[1]).bit_length() + 7) // 8
        if k == "workchain":
            a = self.ev(t[1])
            return int(a[3:11], 2) - 256 * int(a[3]) if len(a) == 267 else self.no()
        if k == "account":
            a = self.ev(t[1])
            return int(a[11:], 2) if len(a) == 267 else self.no()
        if k == "addrpart":
            return int(self.ev(t[1])[:2], 2)
        if k == "addrof":
            return "100" + num_bits(int(t[1]) if isinstance(t[1], (int, str)) else self.ev(t[1]), 8) + num_bits(self.ev(t[2]), 256)
        if k == "hash":
            return int.from_bytes(self.as_cell(self.ev(t[1])).hash, "big")
        if k == "c":
            return self.cell(t[1])
        if k == "ref":
            c = self.as_cell(self.ev(t[1]))
            i = self.ev(t[2]) + (t[1][3] if tag(t[1]) == "slice" and isinstance(t[1][3], int) else 0)
            return c.refs[i] if i < len(c.refs) else self.no()
        if k == "slice":
            p = self.position(t[1], t[2]) if isinstance(t[2], str) else self.ev(t[2])
            c = self.cell(t[1])
            r = t[3] if isinstance(t[3], int) else self.ev(t[3])
            return Cell(c.bits[p:], c.refs[r:])
        if k == "bits-of":
            return "".join(self.seg(s) for s in t[1:])
        if k == "cell":
            refs = []
            for r in t[2]:
                x = self.ev(r[1]) if tag(r) == "refs" else self.ev(r)
                refs += self.as_cell(x).refs if tag(r) == "refs" else [self.as_cell(x)]
            return Cell("".join(self.seg(s) for s in t[1]), refs)
        if k == "size":
            x = self.ev(t[1])
            return len(x.bits if isinstance(x, Cell) else x)
        if k == "refcount":
            return len(self.as_cell(self.ev(t[1])).refs)
        if k == "app":
            xs = [self.ev(x) for x in t[2:]]
            if t[1] == "land":
                return xs[0] & xs[1]
            if t[1] == "lor":
                return xs[0] | xs[1]
            if t[1] == "rshiftPow2Round" and xs[2] == -1:
                return xs[0] >> xs[1]
            if t[1] in ("bitsRemaining", "refsRemaining"):
                return len(xs[0].bits if t[1][0] == "b" else xs[0].refs)
        return self.no()

    def no(self):
        raise Unknown("a term")

    def as_cell(self, x):
        return x if isinstance(x, Cell) else self.no()

    def seg(self, s):
        n, v = s[0], self.ev(s[1])
        if isinstance(v, Cell):
            return v.bits
        if isinstance(v, str):
            return v
        if n == "coins":
            return coins_bits(v)
        if n is None:
            return self.no()
        return num_bits(v, n if isinstance(n, int) else self.ev(n))

    def same(self, a, b):
        if isinstance(a, Cell) and isinstance(b, Cell):
            return a.hash == b.hash
        if isinstance(a, Cell) and isinstance(b, str):
            return a.bits == b and not a.refs
        if isinstance(b, Cell) and isinstance(a, str):
            return self.same(b, a)
        if isinstance(a, str) and isinstance(b, int):
            return a != "" and int(a, 2) == b
        if isinstance(a, int) and isinstance(b, str):
            return self.same(b, a)
        return a == b

    def holds(self, c):
        """Whether the condition holds, `None` if this module cannot tell."""
        k = tag(c)
        try:
            if k == "not":
                x = self.holds(c[1])
                return None if x is None else not x
            if k in ("and", "or"):
                xs = [self.holds(x) for x in c[1:]]
                if k == "and":
                    return False if False in xs else None if None in xs else True
                return True if True in xs else None if None in xs else False
            if k in ("=", "≠"):
                if tag(c[2]) == "none":
                    r = self.ev(c[1]) in ("0", "00", None)
                else:
                    r = self.same(self.ev(c[1]), self.ev(c[2]))
                return r == (k == "=")
            if k in ("<", "≤", ">", "≥"):
                a, b = self.ev(c[1]), self.ev(c[2])
                if not isinstance(a, int) or not isinstance(b, int):
                    return None
                return {"<": a < b, "≤": a <= b, ">": a > b, "≥": a >= b}[k]
            if k in ("isbounced", "bounced"):
                return self.bounced
            if k == "nobits":
                return self.as_cell(self.ev(c[1])).bits == ""
            if k == "norefs":
                return not self.as_cell(self.ev(c[1])).refs
            if k == "special":
                return False
            if k == "haverefs":
                return len(self.as_cell(self.ev(c[1])).refs) >= self.ev(c[2])
            if k == "havebits":
                return len(self.as_cell(self.ev(c[1])).bits) >= self.ev(c[2])
            if k == "fits":
                x = self.ev(c[1])
                return 0 <= x < 1 << 120 if c[2] == "coins" else c[2][0] <= x < c[2][1]
            if k == "std":
                x = self.ev(c[1])
                return (x.bits if isinstance(x, Cell) else x)[:3] == "100"
            if k == "true":
                return True
        except (Unknown, ValueError, IndexError, TypeError, KeyError, OverflowError):
            return None
        return None

    # -- the equations

    def put(self, t, v, by):
        """Gives the term `t` the value `v`, if it is a value of its own that no other equation than `by` gave."""
        k = tag(t)
        key = repr(t[:3])
        if self.given.get(key, by) != by:
            return False
        if k == "sender" or k == "f" and t[1] == "msg" and t[2] == "4":
            if not isinstance(v, str) or len(v) != 267:
                return False
            self.sender = v
        elif k == "f" and (t[1], t[2]) in self.val:
            kind, ln = next((kd, ln) for o, kd, ln in self.layouts[t[1]] if o == t[2])
            if kind in ("u", "i", "coins"):
                v = int(v, 2) if isinstance(v, str) and v else v
                if not isinstance(v, int):
                    return False
            elif not isinstance(v, str):
                if not isinstance(v, int) or not ln:
                    return False
                v = num_bits(v, ln)
            if kind.startswith("="):
                return False
            self.val[(t[1], t[2])] = v
        elif k == "v" and t[1] in ("val", "bal", "gv") and isinstance(v, int):
            self.num[t[1]] = v
        elif k in ("workchain", "account") and isinstance(v, int):
            a = self.ev(t[1])
            if len(a) != 267:
                a = self.addrs[0]
            self.built = {}
            return self.put(t[1], a[:3] + num_bits(v, 8) + a[11:] if k == "workchain" else a[:11] + num_bits(v, 256), self.given.get(repr(t[1][:3]), by))
        else:
            return False
        self.given[key] = by
        self.built = {}
        return True

    def solve(self, conds):
        eqs, sigs = [], []

        def split(c, yes=True):
            k = tag(c)
            if k == "not":
                split(c[1], not yes)
            elif k == "and" and yes or k == "or" and not yes:
                for x in c[1:]:
                    split(x, yes)
            elif k in ("isbounced", "bounced"):
                self.bounced = yes
            elif k in ("=", "≠") and (k == "=") == yes:
                eqs.append(c)
            elif k in ("=", "≠") and tag(c[2]) == "none":
                eqs.append(["given", c[1]])
            elif k == "sig" and yes:
                sigs.append(c)
        for c in conds:
            split(c)
        self.given.clear()
        for _ in range(4):
            for j, c in enumerate(eqs):
                try:
                    if c[0] == "given":
                        if self.ev(c[1]) in ("0", "00"):
                            self.put(c[1], self.addrs[0] if len(self.ev(c[1])) == 2 else "1", j)
                        continue
                    if tag(c[2]) == "none":
                        self.put(c[1], "00" if c[1][3] in ("addr", "std") else "0", j)
                        continue
                    for a, b in ((c[1], c[2]), (c[2], c[1])):
                        try:
                            v = self.ev(b)
                        except Unknown:
                            continue
                        if isinstance(v, (int, str)) and self.put(a, v, j):
                            break
                except (Unknown, ValueError, IndexError, TypeError, KeyError):
                    pass
        # the signatures last: of what the message holds then
        for c in sigs:
            self.key = self.key or Key(self.rnd.randbytes(32))
            self.given.pop(repr(c[3][:3]), None)
            self.put(c[3], int.from_bytes(self.key.public, "big") if self.kind_of(c[3]) == "u" else num_bits(int.from_bytes(self.key.public, "big"), 256), "key")
        for c in sigs:
            try:
                h = self.ev(c[1])
                s = self.key.sign(h.to_bytes(32, "big") if isinstance(h, int) else bytes(int(h[i:i + 8], 2) for i in range(0, len(h), 8)))
                self.given.pop(repr(c[2][:3]), None)
                self.put(c[2], num_bits(int.from_bytes(s, "big"), 512), "signature")
            except (Unknown, ValueError, TypeError, AttributeError):
                pass

    def kind_of(self, f):
        return next((k for o, k, _ in self.layouts.get(f[1], []) if o == f[2]), None) if tag(f) == "f" else None

    # -- the message

    def message(self):
        body = self.cell("body") if "body" in self.layouts or self.nrefs.get("body") else Cell(self.val.get(("body", "0"), ""))
        if self.external:
            return Cell("1000" + self.me + "0000" + "0" + "1", [body])
        head = "01" + str(self.bounce // 2) + str(int(self.bounced)) + self.sender + self.me + coins_bits(self.num["val"]) + "0" + "0000" + coins_bits(self.fwd) + \
            num_bits(1000000, 64) + num_bits(self.now, 32) + "0" + "1"
        return Cell(head, [body])


def build(path, end, variables, external, seed, tries=400):
    """A case that should take the path: `None` if none was found. `end`: the end of its loop, if it goes into one."""
    rnd = random.Random(seed)
    cs = [w.simplify(t["cond"]) for p in ([path] if end is path else [path, end]) for t in p["trail"] if "cond" in t]
    layouts = path["layouts"] + ([] if end is path else end["layouts"])
    trees = cs + [path["outcome"], end["outcome"]]
    best = None
    for _ in range(tries):
        try:
            t = Try(rnd, layouts, trees, variables, external)
            for name in list(t.nrefs) + ["body", "data"]:
                t.val[(name, "refs")] = rnd.choice([0, 0, 1])
            t.solve(cs)
            bad = sum(t.holds(c) is False for c in cs)
            if best is None or bad < best[0]:
                best = (bad, {"msg": t.message().boc().hex(), "data": t.cell("data").boc().hex(), "me": t.me, "value": t.num["val"],
                              "balance": max(t.num["bal"], t.num["val"]), "now": t.now, "gv": t.num["gv"]})
            if bad == 0:
                break
        except (Unknown, ValueError, OverflowError):
            continue
    return best and {**best[1], "open": best[0]}


def cases(m, external, per_path=3):
    """The cases for every path of the map `m` that commits: `(number of the path, case)`."""
    out = []
    loops = {l["name"]: l for l in m["loops"]}
    for i, p in enumerate([p for p in m["paths"] if p["kind"] != "fail"]):
        for s in range(per_path):
            end, variables = p, {}
            if p["kind"] == "loop":
                variables = {a["name"]: a["new"] for a in p["outcome"]["args"]}
                ends = [q for q in loops.get(p["outcome"]["loop"], {"paths": []})["paths"] if q["kind"] == "commit"]
                if ends:
                    end = ends[s % len(ends)]
            c = build(p, end, variables, external, 1000 * i + s)
            if c:
                out.append({**c, "path": i + 1})
    return out

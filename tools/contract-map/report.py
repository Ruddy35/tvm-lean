"""The behaviour map as a page for people: from the JSON of `#contract_map_json`
(TvmLean/Proofs/Check/MapReport.lean) to Markdown, in English or Russian (`markdown(..., lang)`). First what the
contract does in plain words, then the exact table, then what is not covered. The words are a reading of the terms of
the theorem and the flags are heuristics: neither is a proof."""
from __future__ import annotations

import json
import re
import sys

import answers
import words as w
from words import T, about, classify, cond, expr, key, norm, num, simplify, tag, walk

KINDS = ["ext", "int", "tt"]


def kind_name(k):
    return {"ext": T("External message", "Внешнее сообщение"), "int": T("Internal message", "Внутреннее сообщение"),
            "tt": T("Tick-tock", "Tick-tock")}[k]


# ---- the paths prepared ----------------------------------------------------------------------------

def drop_sizes(c):
    """`enough bits and the bits are X`: the second part says it."""
    if c[0] in ("and", "or"):
        parts = [drop_sizes(x) for x in c[1:]]
        keep = [x for x in parts if classify(x) not in ("size", "limit", "width")]
        if keep and len(keep) < len(parts):
            parts = keep
        return parts[0] if len(parts) == 1 else [c[0]] + parts
    return c


def origins(p):
    """The cells of a path that came out of a dictionary (`["found", ...]`), renamed by where the dictionary is: `body.value1`,
    `data.value1`, ..., so that a value of the request's dictionary is known for a part of the request."""
    new = {}

    def cell(t):
        while isinstance(t, list) and tag(t) in ("ref", "some"):
            t = t[1]
        return t[1] if tag(t) in ("c", "slice", "f") and isinstance(t[1], str) else None

    for t in p["trail"]:
        c = t.get("cond")
        if not c or c[0] != "found" or not c[2]:
            continue
        root = cell(simplify(c[2][-2] if "DICT" in c[1] and len(c[2]) >= 2 else c[2][0])) or ""
        root = new.get(root.split("^")[0], root)
        for x in c[3]:
            y = cell(simplify(x))
            if y and re.fullmatch(r"cell\d+", y) and y not in new:
                new[y] = "%s.value%d" % (re.split(r"[.^]", root)[0] or "any", len(new) + 1)

    def rename(x):
        if isinstance(x, dict):
            return {k: v if k in ("raw", "dataRaw", "actionsRaw", "continues") else rename(v) for k, v in x.items()}
        if isinstance(x, list):
            return [rename(y) for y in x]
        if isinstance(x, str) and x.startswith("cell"):
            b, *r = x.split("^")
            return "^".join([new.get(b, b)] + r)
        return x
    if new:
        for k in ("trail", "outcome", "layouts"):
            p[k] = rename(p[k])


def optionals(p):
    """The bits of the data that say whether a cell follows (a dictionary, an optional cell: the paths know them, `=0`, `=1`), each
    with its cell as one field, if the cells of the data the path speaks of are all of such fields: `p["optional"]`, the
    fields by their offsets, each with the number of its cell (`None`: empty)."""
    p["optional"] = {}
    ls = [l for l in p["layouts"] if l["cell"] == "data"]
    if len(ls) != 1:
        return
    opt = [(off, kind == "=1") for off, kind, ln in ls[0]["fields"] if kind in ("=0", "=1") and ln == 1]
    full = [off for off, some in opt if some]
    text = json.dumps([[t.get("cond") for t in p["trail"]], p["outcome"].get("data"), p["outcome"].get("actions")])
    refs = {int(m) for m in re.findall(r'"data\^(\d+)', text) + re.findall(r'\["ref", \["c", "data"\], \["n", (\d+)\]\]', text)}
    if not opt or any(i >= len(full) for i in refs):
        return
    p["optional"] = {off: full.index(off) if some else None for off, some in opt}
    p["trail"], new = as_optional(p["trail"], p["optional"]), p["outcome"].get("data")
    p["outcome"] = as_optional(p["outcome"], p["optional"])
    if new == ["c", "data"]:
        p["outcome"]["data"] = new
    ls[0]["fields"] = [[off, "dict", 1] if off in p["optional"] else [off, kind, ln] for off, kind, ln in ls[0]["fields"]]


def as_optional(x, opt):
    """The trees `x` with the optional cells of the data (`optionals`) as fields."""
    if isinstance(x, dict):
        return {k: v if k in ("raw", "dataRaw", "actionsRaw", "continues") else as_optional(v, opt) for k, v in x.items()}
    if not isinstance(x, list):
        return x
    if x[:1] == ["="] and len(x) == 3 and tag(x[1]) == "f" and x[1][1] == "data" and x[1][2] in opt and tag(x[2]) == "lit":
        c = ["=", ["f", "data", x[1][2], "dict", 1], ["none"]]
        return c if x[2][1] == "0" else ["not", c]
    if x[:1] == ["ref"] and x[1] == ["c", "data"] and tag(x[2]) == "n":
        return as_optional(["c", "data^%s" % x[2][1]], opt)
    if len(x) == 2 and x[0] == "c" and re.fullmatch(r"data\^\d+", str(x[1])):
        for off, i in opt.items():
            if i == int(x[1][5:]):
                return ["f", "data", off, "dict", 1]
    return [as_optional(y, opt) for y in x]


def prepare(p):
    """The conditions of a path normalized, with their classes: `p["steps"]`, a list of `{"event"}` or
    `{"c", "cls", "raw"}`."""
    origins(p)
    optionals(p)
    out, seen = [], set()
    for t in p["trail"]:
        if "event" in t:
            out.append(t)
        elif "cond" in t:
            c = drop_sizes(norm(simplify(t["cond"])))
            for x in c[1:] if c[0] == "and" else [c]:
                k = key(x)
                if k in seen or x[0] in ("=", "≤") and x[1] == x[2] or x[0] == "true":
                    continue
                seen.add(k)
                out.append({"c": x, "cls": classify(x), "raw": t["raw"]})
    # the flag an update of a dictionary leaves (`DICTADD`, `DICTDEL`, ...): what it was found to be, said with the update
    for t in out:
        if "c" in t and t["c"][0] == "found" and t["c"][3] and tag(t["c"][3][-1]) == "v":
            for u in out:
                if "c" in u and u["c"][0] in ("=", "≠") and u["c"][1] == t["c"][3][-1] and num(u["c"][2]) == 0:
                    t["c"] = t["c"][:3] + [t["c"][3][:-1] + [["n", 0 if u["c"][0] == "=" else -1]]]
                    u["cls"] = "width"
    p["steps"] = out
    p["outcome"] = simplify_all(p["outcome"])


def simplify_all(x):
    if isinstance(x, dict):
        return {k: simplify_all(v) for k, v in x.items()}
    if isinstance(x, list):
        return simplify(x) if tag(x) else [simplify_all(y) for y in x]
    return x


def conds(p, *cls):
    return [t for t in p["steps"] if "c" in t and (not cls or t["cls"] in cls)]


def all_paths(m):
    return m["paths"] + [q for l in m["loops"] for q in l["paths"]]


def loops_of(m):
    return {l["name"]: l for l in m["loops"]}


def ends_through(m, path, seen=()):
    """The ends a path reaches: itself, or, if it goes on into a loop, the ends of the loop, each with the
    conditions of the path before it; and what each iteration does."""
    if path["kind"] != "loop":
        return [(path, [])]
    name = path["outcome"]["loop"]
    if name in seen or name not in loops_of(m):
        return [(path, [])]
    loop = loops_of(m)[name]
    rounds = [p for p in loop["paths"] if p["kind"] == "again"]
    out = []
    for p in loop["paths"]:
        if p["kind"] in ("again", "outer", "fail"):
            continue
        for end, more in ends_through(m, p, seen + (name,)):
            q = dict(end)
            q["steps"] = path["steps"] + end["steps"]
            q["layouts"] = path["layouts"] + end["layouts"]
            q["op"], q["arg_names"], q["header"] = path["op"], path["arg_names"], path["header"]
            if path.get("optional"):
                q["optional"], q["outcome"] = path["optional"], as_optional(end["outcome"], path["optional"])
            out.append((q, [(name, r) for r in rounds] + more))
    return out


def round_actions(r):
    return [x for a in r["outcome"].get("args", []) for x in a.get("actions", []) if x["kind"] != "list"]


# ---- the message: op codes and arguments -----------------------------------------------------------

def op_of(p):
    for t in conds(p, "op"):
        c = t["c"]
        if c[0] == "=":
            n = num(c[2]) if num(c[2]) is not None else num(c[1])
            f = c[1] if tag(c[1]) == "f" else c[2]
            if f[4] == 32:
                return n
    return None


def body_fields(p):
    out = []
    for l in p["layouts"]:
        if l["cell"] == "body":
            for off, kind, ln in l["fields"]:
                if kind != "rest" and not kind.startswith("="):
                    out.append((off, kind, ln))
    # (read without a layout)
    for x in walk([t.get("c") for t in p["steps"]] + [p["outcome"]]):
        if tag(x) == "f" and x[1] == "body" and x[3] != "rest" and not str(x[3]).startswith("=") and all(o != x[2] for o, _, _ in out):
            out.append((x[2], x[3], x[4]))
    return out


# the header of an internal message (TL-B `int_msg_info$0`)
HEADER = [("flags", 4), ("sender", "addr"), ("own_address", "addr"), ("value", "coins"), ("extra", 1), ("ihr_fee", "coins"),
          ("fwd_fee", "coins"), ("lt", 64), ("time", 32)]


def schema_names(fields, op, schema=None):
    """The names of a standard's fields for those the code reads, where the widths agree."""
    if op not in w.OPS and schema is None:
        return {}
    todo, out = list(schema or w.OPS[op][2]), {}
    for off, kind, ln in fields:
        if off == "0" and schema is None:
            continue
        got = []
        if todo and isinstance(ln, int) and kind not in ("std",):
            n = ln
            while todo and isinstance(todo[0][1], int) and todo[0][1] <= n:
                got.append(todo[0][0])
                n -= todo[0][1]
                todo.pop(0)
            if n and got:
                break
        elif todo and (todo[0][1] == kind or todo[0][1] == "addr" and kind in ("std", "raw")):
            got = [todo.pop(0)[0]]
        if not got:
            break
        out[off] = "+".join(got)
    return out


def name_args(maps):
    """The names of the fields of the messages, by op code: a standard's, or by their use, or `arg1`, ..."""
    groups = {}
    for k, m in maps.items():
        for p in all_paths(m):
            p["op"] = op_of(p)
            p["header"] = {} if k.startswith("ext") else schema_names(
                [f for l in p["layouts"] if l["cell"] == "msg" for f in l["fields"] if f[1] != "rest"], None, HEADER)
            groups.setdefault((k[:3], p["op"]), []).append(p)
    table = []
    for (k, op), ps in groups.items():
        fields = {}
        for p in ps:
            for off, kind, ln in body_fields(p):
                if off not in fields or w.KIND_RANK.get(kind, 0) > w.KIND_RANK.get(fields[off][0], 0):
                    fields[off] = (kind, ln)
        fs = [(o, *fields[o]) for o in sorted(fields, key=w.off_key)]
        names, roles = {}, {}
        if op is None and any(p["kind"] != "fail" for p in ps) or op is not None:
            names = schema_names(fs, op)
            if len({o for o in names}) and any(o not in names and o != "0" and w.off_key(o) < w.off_key(max(names, key=w.off_key)) for o in fields):
                names = {}
            for p in ps:
                for t in conds(p):
                    c = t["c"]
                    for x in walk(c):
                        if x[0:1] == ["sig"] and tag(x[2]) == "f" and x[2][1] == "body":
                            roles[x[2][2]] = "signature"
                        if x[0:1] == ["sig"] and tag(x[2]) == "read":
                            pass
                    if c[0] in ("<", "≤", ">", "≥") and ["param", 3] in c[1:3]:
                        o = c[1] if c[2] == ["param", 3] else c[2]
                        if tag(o) == "f" and o[1] == "body":
                            roles[o[2]] = "deadline"
        i = 0
        for off, kind, ln in fs:
            if off == "0" and op is not None:
                continue
            i += 1
            if off not in names:
                nm = roles.get(off)
                names[off] = nm if nm and nm not in names.values() else "arg%d" % i
        for p in ps:
            p["arg_names"] = names
        if any(p["kind"] != "fail" for p in ps):
            table.append((k, op, [(names.get(o), o, kd, ln) for o, kd, ln in fs if not (o == "0" and op is not None)], ps))
    return table


class In:
    """The words of a path use the names of its message."""

    def __init__(self, p):
        self.p = p

    def __enter__(self):
        self.old = w.NAMES.args, w.NAMES.header
        w.NAMES.args, w.NAMES.header = self.p.get("arg_names", {}), self.p.get("header", {})

    def __exit__(self, *_):
        w.NAMES.args, w.NAMES.header = self.old


def op_words(op):
    if op in w.OPS:
        nm, std, _ = w.OPS[op]
        return T("op `%s` (looks like `%s` of %s)", "операция `%s` (похоже на `%s` из %s)") % (w.op_number(op), nm, std)
    return T("op `%s`", "операция `%s`") % w.op_number(op)


# ---- the data after a path -------------------------------------------------------------------------

def with_offsets(segs):
    """The fields of bits written out with their offsets, as the layouts count them."""
    out, base, n = [], "", 0
    for ln, t in segs:
        off = str(n) if not base else "%s~%d" % (base, n)
        out.append((off, ln, t))
        if isinstance(ln, int):
            n += ln
        else:
            base, n = off, 0
    return out


def data_changes(p):
    """`None`: the data stays; else the changes `[(name, kind of field, new, tree of the old)]`, or `[]` and the whole."""
    d = p["outcome"].get("data")
    if d is None or d == ["c", "data"]:
        return None
    if tag(d) != "cell":
        return [("data", None, d, None)]
    known = {o: k for l in p["layouts"] if l["cell"] == "data" for o, k, _ in l["fields"]}
    out = []
    opt, cells = p.get("optional", {}), list(d[2])
    for off, ln, t in with_offsets(d[1]):
        if off in opt and tag(t) == "lit" and t[1] in ("0", "1"):
            # an optional cell: the bit and the cell as one field
            new = ["none"] if t[1] == "0" else cells.pop(0) if cells else ["…"]
            if not (new == ["none"] and opt[off] is None or new[:3] == ["f", "data", off]):
                out.append((w.NAMES.field("data", off) or "data[%s]" % off, "ref", new, ["f", "data", off]))
            continue
        if tag(t) == "f" and t[1] == "data" and t[2] == off or t[:3] == ["slice", "data", off]:
            continue
        if known.get(off, "").startswith("=") and tag(t) == "lit" and known[off][1:] == t[1]:
            continue
        nm = w.NAMES.field("data", off) or "data[%s]" % off
        old = ["f", "data", off]
        out.append((nm, ln, t, old))
    i = len([x for x in opt.values() if x is not None])
    for r in cells:
        if tag(r) == "refs" or r == ["c", "data^%d" % i]:
            i += 1
            continue
        out.append(("ref%d" % i, "ref", r, ["c", "data^%d" % i]))
        i += 1
    return out


def is_field(t, old):
    return tag(t) == "f" and old is not None and t[:3] == old[:3]


def change_words(ch):
    nm, _, t, old = ch
    if tag(t) in ("+", "-") and is_field(t[1], old):
        return (T("add %s to `%s`", "прибавить %s к `%s`") if t[0] == "+" else T("subtract %s from `%s`", "вычесть %s из `%s`")) % (value_words(t[2]), nm)
    if tag(t) == "+" and is_field(t[2], old):
        return T("add %s to `%s`", "прибавить %s к `%s`") % (value_words(t[1]), nm)
    if t == ["none"]:
        return T("empty `%s`", "очистить `%s`") % nm
    return T("set `%s` to %s", "записать в `%s` %s") % (nm, value_words(t))


def value_words(t):
    return "`%s`" % short(expr(t))


def short(s, n=160):
    return s if len(s) <= n else s[:n - 1] + "…"


def change_text(ch):
    return "`%s` := `%s`" % (ch[0], expr(ch[2]))


# ---- the messages sent -----------------------------------------------------------------------------

class Bits:
    """The fields of a message written out, read from the front."""

    def __init__(self, segs):
        self.items = [["bits", t[1]] if tag(t) == "lit" else ["t", ln, t] for ln, t in segs]

    def norm(self):
        while self.items and self.items[0] == ["bits", ""]:
            self.items.pop(0)
        while len(self.items) > 1 and self.items[0][0] == "bits" and self.items[1][0] == "bits":
            self.items[0:2] = [["bits", self.items[0][1] + self.items[1][1]]]

    def peek(self, n):
        self.norm()
        return self.items[0][1][:n] if self.items and self.items[0][0] == "bits" and len(self.items[0][1]) >= n else None

    def take(self, n):
        b = self.peek(n)
        if b is None:
            raise ValueError
        self.items[0][1] = self.items[0][1][n:]
        return b

    def term(self):
        self.norm()
        if self.items and self.items[0][0] == "t":
            _, ln, t = self.items.pop(0)
            return ln, t
        raise ValueError

    def left(self):
        self.norm()
        return self.items


def rest_text(items):
    return [w.bits_text(x[1]) if x[0] == "bits" else w.seg_text([x[1], x[2]]) for x in items]


def parse_message(t):
    """The parts of a message the contract builds (TL-B `message$_`): a dict, or `None`."""
    if tag(t) != "cell":
        return None
    b, refs = Bits([list(s) for s in t[1]]), [r for r in t[2]]
    try:
        m = {}
        if b.peek(2) == "11":
            b.take(2)
            m["external"] = True
            m["rest"] = ", ".join(rest_text(b.left()) + ["^" + expr(r) for r in refs])
            return m
        head = b.take(6)
        if head[0] != "0" or head[4:] != "00":
            return None
        m["bounce"] = head[2] == "1"
        if b.peek(3) == "100":
            b.take(3)
            wc = str(int(b.take(8), 2)) if b.peek(8) is not None else None
            if wc is None:
                ln, x = b.term()
                wc = expr(x)
            ln, x = b.term()
            m["dest"] = ["addrof", wc, x]
        elif b.peek(2) == "00":
            b.take(2)
            m["dest"] = ["none"]
        else:
            m["dest"] = b.term()[1]
        if b.peek(4) == "0000":
            b.take(4)
            m["value"] = ["n", 0]
        elif b.peek(4) is not None:
            k = int(b.take(4), 2)
            m["value"] = ["n", int(b.take(8 * k), 2)]
        else:
            ln, m["value"] = b.term()
            if ln != "coins":
                return None
        for n in (1, 4, 4):
            if b.take(n) != "0" * n:
                return None
        b.take(96)
        if b.take(1) == "1":
            in_ref = b.take(1) == "1"
            if in_ref:
                m["init"] = refs.pop(0)
            else:
                # split_depth, special, code, data, library
                bits = b.take(5)
                m["init"] = ["cell", [], [refs.pop(0) for x in bits[2:4] if x == "1"]]
        if b.peek(1) is not None:
            if b.take(1) == "1" and refs and not b.left():
                r = refs.pop(0)
                # (the body as it is, for standard_orders.py)
                if tag(r) == "cell":
                    m["segments"], m["bodyRefs"] = r[1], len(r[2])
                m["body"] = expr(r)
                return m
        body = b.left()
        m["segments"], m["bodyRefs"] = [(len(x[1]), ["lit", x[1]]) if x[0] == "bits" else (x[1], x[2]) for x in body], len(refs)
        if b.peek(32) is not None:
            m["op"] = int(b.take(32), 2)
        m["body"] = ", ".join(rest_text(b.left()) + ["^" + expr(r) if tag(r) != "refs" else expr(r) for r in refs])
        return m
    except (ValueError, IndexError):
        return None


def from_request(t):
    """Whether the tree is (a part of) the incoming message as it is."""
    return tag(t) in ("c", "f", "slice") and str(t[1]).startswith(("body", "msg")) or t == w.SENDER


def address_words(t):
    if t == w.SENDER:
        return T("the sender", "отправителю")
    if tag(t) == "f" and str(t[1]).startswith("data"):
        return T("the address in `%s`", "на адрес из `%s`") % expr(t)
    if from_request(t):
        return T("the address given in the message (`%s`)", "на адрес из сообщения (`%s`)") % expr(t)
    if tag(t) == "none":
        return T("nobody (no address)", "никому (адрес пуст)")
    if tag(t) == "addrof":
        x = t[2]
        if tag(x) == "hash":
            return T("the address computed from %s (workchain %s)",
                     "на адрес, вычисленный из %s (воркчейн %s)") % (value_words(x[1]), t[1])
        return T("the account `%s` (workchain %s)", "на счёт `%s` (воркчейн %s)") % (short(expr(x)), t[1])
    return "`%s`" % short(expr(t)) if w.LANG == "en" else "на `%s`" % short(expr(t))


def mode_words(mode):
    n = num(mode)
    if n is None:
        return T("the mode `%s` chosen by the request", "режим `%s` выбирает запрос") % expr(mode) if about(mode, from_request) else \
            T("the mode `%s`", "режим `%s`") % expr(mode)
    out = []
    if n & 1:
        out.append(T("fees paid apart", "комиссии отдельно"))
    if n & 2:
        out.append(T("errors ignored", "ошибки пропускаются"))
    if n & 16:
        out.append(T("a failure bounces the transaction", "при ошибке возврат"))
    if n & 32:
        out.append(T("the account destroyed if empty", "пустой счёт удаляется"))
    return T("mode %d", "режим %d") % n + (" (%s)" % ", ".join(out) if out else "")


def value_of(msg, mode):
    n = num(mode) or 0
    v = msg.get("value")
    if n & 128:
        return T("**the whole balance**", "**весь баланс**")
    if n & 64:
        x = T("the rest of the value that came in", "остаток пришедших денег")
        return x if num(v) == 0 else T("%s plus `%s`", "%s плюс `%s`") % (x, expr(v))
    if num(v) == 0:
        return T("no money", "без денег")
    return "`%s`" % short(expr(v)) + ("" if num(v) is None else T(" nanotons", " нанотон"))


def action_words(a, value=None):
    """An action in words; `value`: written in the place of its amount."""
    if a["kind"] == "send":
        msg = parse_message(a["message"])
        if msg is None:
            t = a["message"]
            if about(t, from_request) and tag(t) != "cell":
                return T("send **any message the request carries** (`%s`), %s", "отправить **любое сообщение из запроса** (`%s`), %s") % (expr(t), mode_words(a["mode"]))
            return T("send the message `%s`, %s", "отправить сообщение `%s`, %s") % (short(expr(t)), mode_words(a["mode"]))
        if msg.get("external"):
            return T("write a log message (external out)", "записать сообщение-журнал (external out)")
        s = T("send %s to %s", "отправить %s %s") % (value or value_of(msg, a["mode"]), address_words(msg["dest"]))
        if "op" in msg:
            s += T(" with %s", " с сообщением: %s") % op_words(msg["op"])
        if "init" in msg:
            s += T(" and deploy it if it is not there", " и развернуть его, если его нет")
        return s + ", " + mode_words(a["mode"])
    if a["kind"] == "reserve":
        return T("keep back `%s` of the balance (reserve, mode %s)", "оставить на счёте `%s` (reserve, режим %s)") % (short(expr(a["amount"])), expr(a["mode"]))
    if a["kind"] == "setcode":
        return T("**replace the contract's code** by `%s`", "**заменить код контракта** на `%s`") % short(expr(a["code"]))
    if a["kind"] == "setlibcode":
        return T("publish or remove the library `%s`", "опубликовать или убрать библиотеку `%s`") % short(expr(a["code"]))
    if a["kind"] == "changelib":
        return T("change the library `%s`", "изменить библиотеку `%s`") % short(expr(a["library"]))
    return T("the actions of `%s`", "действия из `%s`") % short(expr(a.get("from", "?")))


def action_text(a):
    """An action for the exact table."""
    if a["kind"] == "send":
        msg = parse_message(a["message"])
        mode = T("mode", "режим") + " `%s`" % expr(a["mode"])
        if msg is None or msg.get("external"):
            return "**send** %s: `%s`" % (mode, expr(a["message"]))
        d = msg["dest"]
        dest = "`%s:%s`" % (d[1], expr(d[2])) if tag(d) == "addrof" else "`%s`" % (expr(d) if d != ["none"] else "addr_none")
        parts = [T("to", "кому") + " " + dest, T("value", "сумма") + " `%s`" % expr(msg["value"]), "bounce `%s`" % str(msg["bounce"]).lower()]
        if "init" in msg:
            parts.append("init `%s`" % expr(msg["init"]))
        if "op" in msg:
            parts.append("op `%s`" % w.op_number(msg["op"]) + (" (%s?)" % w.OPS[msg["op"]][0] if msg["op"] in w.OPS else ""))
        if msg.get("body"):
            parts.append(T("body", "тело") + " `%s`" % msg["body"])
        return "**send** %s: %s" % (mode, ", ".join(parts))
    if a["kind"] == "list":
        return T("the actions before (`%s`)", "прежние действия (`%s`)") % expr(a.get("from", "?"))
    f = ", ".join("%s `%s`" % (k, expr(a[k])) for k in ("mode", "amount", "extra", "code", "library") if k in a)
    return "**%s** %s" % (a["kind"], f)


# ---- who may -----------------------------------------------------------------------------------------

def rights(p):
    """What ties the path to somebody: `[(kind, tree)]` of the sender's equalities and the signatures."""
    out = []
    for t in conds(p):
        c = t["c"]
        if c[0] == "=" and w.SENDER in c[1:3]:
            out.append(("sender", c[2] if c[1] == w.SENDER else c[1]))
        elif c[0] == "=" and any(tag(x) in ("account", "workchain") and x[1] == w.SENDER for x in c[1:3]):
            x = c[2] if tag(c[1]) in ("account", "workchain") and c[1][1] == w.SENDER else c[1]
            if tag(x) not in ("n", "workchain"):
                out.append(("sender", x))
        elif c[0] == "sig":
            out.append(("sig", c[3]))
        elif c[0] == "found" and re.match(r"DICT[IU]?GET(REF|$)", c[1].split(" ")[0]) and len(c[2]) >= 3 and len(c[3]) >= 2 and about(
                c[2][-3], lambda x: x == w.SENDER):
            # a value of the dictionary at the sender's address (or its hash): one of its keys
            out.append(("member", c[2][-2]))
        elif c[0] == "or" and t["cls"] in ("sender", "signature") and all(x[0] == "=" and w.SENDER in x[1:3] or x[0] == "sig" for x in c[1:]):
            out.append(("or", [(("sender", x[2] if x[1] == w.SENDER else x[1]) if x[0] == "=" else ("sig", x[3])) for x in c[1:]]))
    return out


def right_words(r):
    k, x = r
    if k == "or":
        return T(" or ", " или ").join(right_words(y) for y in x)
    if k == "member":
        return T("only an address that is a key of the dictionary `%s`", "только адрес, который есть в словаре `%s`") % expr(x)
    if k == "sig":
        if tag(x) == "f" and str(x[1]).startswith("data"):
            return T("whoever holds the key stored in `%s` (by a signature)", "владелец ключа из `%s` (по подписи)") % expr(x)
        return T("whoever signs with the key `%s`", "тот, кто подписал ключом `%s`") % expr(x)
    if tag(x) == "f" and str(x[1]).startswith("data"):
        return T("only the address stored in `%s`", "только адрес, записанный в `%s`") % expr(x)
    if about(x, lambda y: y[0:1] == ["hash"]):
        return T("only the address computed from %s", "только адрес, вычисленный из %s") % value_words(
            next(y for y in walk(x) if y[0:1] == ["hash"])[1])
    if from_request(x):
        return T("the address the message itself names (`%s`): no restriction", "адрес, который называет само сообщение (`%s`): это не ограничение") % expr(x)
    return T("only the address `%s`", "только адрес `%s`") % short(expr(x))


def restricts(r):
    if r[0] == "or":
        return all(restricts(y) for y in r[1])
    return not from_request(r[1])


def bounced(p):
    return any(t["c"] == ["isbounced"] for t in conds(p))


def who(p):
    rs = rights(p)
    out = list(dict.fromkeys(right_words(r) for r in rs))
    if not any(restricts(r) for r in rs):
        # (the network sets the flag `bounced`, a sender cannot: C++ `Transaction::try_action_send_msg`)
        out = [T("**the network**, bringing back a message this contract had sent", "**сеть**, возвращая сообщение, отправленное самим контрактом")
               if bounced(p) else T("**anyone**", "**кто угодно**")] + out
    return out


# ---- what a path does --------------------------------------------------------------------------------

def amount_of(a):
    """The amount of a message sent, in words, if it is one the contract builds."""
    if a["kind"] == "send":
        msg = parse_message(a["message"])
        if msg and not msg.get("external"):
            return value_of(msg, a["mode"])
    return None


def with_amounts(key, vals):
    """What `key` says with the amounts `vals`: one, or how many there are."""
    vals = sorted(set(vals), key=len)
    if len(vals) == 1:
        return key.replace("§", vals[0])
    return key.replace("§", T("one of %d amounts (as %s)", "одну из %d сумм (например, %s)") % (len(vals), vals[0]))


def effects(p, rounds=()):
    """What a path that commits does, in words: `(what, amount)`; empty if nothing changes."""
    out = [(change_words(c), "") for c in (data_changes(p) or [])]
    if len(out) > 6:
        out = [(T("write the data anew", "записать данные заново") + ": " + ", ".join("`%s`" % c[0] for c in data_changes(p)), "")]
    out += [(action_words(a, "§"), amount_of(a) or "") for a in p["outcome"].get("actions", []) if a["kind"] != "list"]
    lists = [a for a in p["outcome"].get("actions", []) if whole_list(a)]
    out += [(action_words(a), "") for a in lists]
    seen = []
    for _, r in rounds:
        for a in round_actions(r):
            s = (T("in a loop, each time: ", "в цикле, каждый раз: ") + action_words(a, "§"), amount_of(a) or "")
            if s not in seen:
                seen.append(s)
    return out + seen


def whole_list(a):
    """Whether the action `a` is a list of actions taken as it is, not the one of a loop or the empty one."""
    return a["kind"] == "list" and tag(a.get("from")) != "v" and a.get("from") != ["cell", [], []]


def is_external(m):
    return m["namespace"].split(".")[-1].startswith("ext")


def accepts(p, rounds=()):
    """Whether the path pays for its gas: an external message without it is dropped, whatever the run commits."""
    trails = [p["steps"]] + [r["steps"] for _, r in rounds]
    return any(t.get("event") in ("ACCEPT", "SETGASLIMIT") for ts in trails for t in ts)


NEUTRAL = {"op", "bounced", "sender", "signature", "end"}


def other_conditions(p):
    """The conditions of a path a reader of the summary wants besides who and what message."""
    out = []
    for t in conds(p):
        c = t["c"]
        if t["cls"] in w.QUIET or t["cls"] in ("op", "bounced") or t["cls"] == "end" and not (c[0] == "nobits" and c[1][:2] == ["slice", "data"]):
            continue
        if c[0] == "found" and rights({"steps": [t]}):
            continue
        if t["cls"] in ("sender", "signature") and (rights({"steps": [t]}) or c[0] in ("≠", "nosig")):
            continue
        if c[0] == "≠" and t["cls"] not in ("data", "body"):
            continue
        s = short(cond(c))
        out.append(s if "`" in s else "`%s`" % s)
    return list(dict.fromkeys(out))


def message_words(p, k):
    """Which message the path is about."""
    if k == "tt":
        return T("the system's tick-tock", "системный tick-tock")
    cs = [t["c"] for t in conds(p)]
    if ["isbounced"] in cs:
        return T("a bounced message", "вернувшееся сообщение (bounced)")
    if p["op"] is not None:
        return T("a message with %s", "сообщение: %s") % op_words(p["op"])
    empty = any(c[0] == "nobits" and c[1][:3] == ["slice", "body", "0"] for c in cs) or any(
        c[0] == "=" and tag(c[1]) == "f" and c[1][1:3] == ["body", "0"] and c[1][4] == 32 and num(c[2]) == 0 for c in cs)
    if empty:
        return T("a plain transfer (no op)", "простой перевод (без кода операции)")
    if any(t["cls"] == "op" for t in conds(p)):
        return T("a message with any other op", "сообщение с любой другой операцией")
    return T("a signed external message", "подписанное внешнее сообщение") if k == "ext" and any(r[0] == "sig" for r in rights(p)) else \
        T("a message", "сообщение")


def label(p):
    return p["constructor"].split(".")[-1]


def summary_lines(k, m):
    """One line per thing the runs of a kind can do: `(who, message, conditions, effects, paths)`, equal ones together."""
    out, quiet = {}, {}
    for p in m["paths"]:
        if p["kind"] == "fail":
            continue
        with In(p):
            for end, rounds in ends_through(m, p):
                if k == "ext" and end["kind"] == "commit" and not accepts(end, rounds):
                    continue
                if end["kind"] == "unmapped":
                    line = (tuple(who(end)), message_words(end, k), (), ((T("NOT MAPPED: what happens then is not known here", "НЕ РАЗОБРАНО: что будет дальше, здесь неизвестно"), ""),))
                    out.setdefault(line, []).append(label(p))
                    continue
                ef = effects(end, rounds)
                if not ef:
                    quiet.setdefault(message_words(end, k), []).append(label(p))
                    continue
                line = (tuple(who(end)), message_words(end, k), tuple(other_conditions(end)), tuple(ef))
                out.setdefault(line, []).append(label(p))
    return out, quiet


def cap(s):
    return s[0].upper() + s[1:] if not s.startswith("**") else "**" + s[2:3].upper() + s[3:]


def ranges(ps):
    """`p3, p4, p5, p9` as `p3–p5, p9`."""
    out = []
    for p in dict.fromkeys(ps):
        m = re.fullmatch(r"(.*?)(\d+)", p)
        if m and out and out[-1][0] == m[1] and out[-1][2] + 1 == int(m[2]):
            out[-1][2] += 1
        elif m:
            out.append([m[1], int(m[2]), int(m[2])])
        else:
            out.append([p, None, None])
    return ", ".join(a if b is None else "%s%d" % (a, b) if b == c else "%s%d, %s%d" % (a, b, a, c) if c == b + 1 else
                     "%s%d–%s%d" % (a, b, a.split(".")[-1], c) for a, b, c in out)


def places(ps):
    return "<sub>(%s)</sub>" % ranges(ps)


def summary(maps):
    out = []
    for k in KINDS:
        m = maps.get(k) or maps.get(k + "Old")
        if not m:
            continue
        lines, quiet = summary_lines(k, m)
        out += ["**%s**" % kind_name(k), ""]
        if not lines and not quiet:
            out += ["- " + (T("No run goes through: every external message is refused.", "Ни одно не проходит: любое внешнее сообщение отклоняется.") if k == "ext" else
                            T("No run goes through.", "Ни один запуск не проходит.")), ""]
            continue
        # the paths of the same people and message together: what all of them do, then what some do besides
        groups = {}
        for (wh, msg, cs, ef), ps in lines.items():
            groups.setdefault((wh, msg), []).append((list(cs), list(ef), ps))
        for (wh, msg), vs in groups.items():
            cc = [c for c in vs[0][0] if all(c in v[0] for v in vs)]
            ce = [e for e in vs[0][1] if all(e in v[1] for v in vs)]
            s = "- %s — %s" % (cap("; ".join(wh)), msg)
            if cc:
                s += T(", if ", ", если ") + ", ".join(cc)
            out.append(s + ": " + places([p for v in vs for p in v[2]]))
            out += ["  - %s" % with_amounts(e[0], [e[1]]) for e in ce]
            # what some of the paths do besides: when, as far as one condition list says it
            more = {}
            for cs, ef, ps in vs:
                for e in ef:
                    if e not in ce:
                        more.setdefault(e[0], []).append((e[1], [c for c in cs if c not in cc], ps))
            for e, l in more.items():
                on = [c for c in l[0][1] if all(c in x[1] for x in l)]
                have = [x[2] for x in l]
                exact = not any(ps not in have and all(c in cs for c in on) for cs, _, ps in vs)
                when_ = T("if ", "если ") + ", ".join(on) if on and exact else (
                    T("in some of the cases with ", "в части случаев, когда ") + ", ".join(on) if on else T("in some cases", "в части случаев"))
                out.append("  - %s: %s %s" % (when_, with_amounts(e, [x[0] for x in l]), places([p for x in l for p in x[2]]) if len(vs) > 1 else ""))
        for msg, ps in quiet.items():
            out.append("- %s — %s %s" % (cap(msg), T(
                "accepted, nothing changes, the money stays.", "принимается, ничего не меняется, деньги остаются.") if k == "int" else
                T("nothing changes.", "ничего не меняется."), places(ps)))
        out.append("")
    return out


# ---- the flags -----------------------------------------------------------------------------------

def flags_of(m, path):
    """The flags of a path that commits (heuristics)."""
    out = []
    with In(path):
        for end, rounds in ends_through(m, path):
            if is_external(m) and end["kind"] == "commit" and not accepts(end, rounds):
                continue
            free = not any(restricts(r) for r in rights(end)) and not bounced(end)
            acts = [a for a in end["outcome"].get("actions", []) if a["kind"] != "list"] + [a for _, r in rounds for a in round_actions(r)]
            if end["kind"] == "unmapped":
                out.append(T("not mapped from here on", "дальше не разобрано"))
            elif free:
                ch = [c[0] for c in data_changes(end) or []]
                if ch:
                    out.append(T("anyone can change %s", "кто угодно может изменить %s") % ", ".join("`%s`" % c for c in ch))
                if acts:
                    out.append(T("anyone can make it act (%s)", "кто угодно может вызвать действия (%s)") % ", ".join(sorted({a["kind"] for a in acts})))
            for a in acts:
                n = num(a["mode"]) if "mode" in a else 0
                if a["kind"] == "send":
                    if n is None:
                        out.append(T("the mode of a message sent is not fixed by the code: `%s`", "режим отправки не задан кодом: `%s`") % expr(a["mode"]))
                    elif n & 128:
                        out.append(T("a message carries the whole balance (mode %d)", "сообщение уносит весь баланс (режим %d)") % n)
                    if n is not None and n & 32:
                        out.append(T("the account may be destroyed (mode %d)", "счёт может быть удалён (режим %d)") % n)
                elif a["kind"] == "setcode":
                    out.append(T("the code of the contract is replaced", "код контракта заменяется"))
                elif a["kind"] in ("setlibcode", "changelib"):
                    out.append(T("the account's public libraries change", "меняются публичные библиотеки счёта"))
            for a in end["outcome"].get("actions", []):
                if whole_list(a):
                    out.append(T("the whole list of actions is taken as it is from `%s`", "список действий берётся целиком из `%s`") % expr(a["from"]))
        # ACCEPT before the first check of rights
        for i, t in enumerate(path["steps"]):
            if t.get("event") == "ACCEPT":
                if not rights({"steps": path["steps"][:i]}):
                    out.append(T("gas is accepted (ACCEPT) before the sender or a signature is checked", "газ принимается (ACCEPT) до проверки отправителя или подписи"))
                break
    return list(dict.fromkeys(out))


# ---- the exact table -------------------------------------------------------------------------------

def esc(s):
    return s.replace("|", "\\|").replace("\n", " ")


def reach_text(needs):
    return ["%s ≥ %s" % (w.cell_name(c), T("%s bits", "%s бит") % o) if "~" not in o else
            T("%s up to `%s`", "%s до `%s` включительно") % (w.cell_name(c), last) for c, (o, last) in needs.items()]


def needs(path, sizes=True):
    """The quiet conditions in short: the version, how many bits each cell must have, how many others."""
    most, other, version = {}, 0, 0
    for t in conds(path):
        c = t["c"]
        if t["cls"] == "version":
            if c[0] == "≤" and num(c[1]) is not None:
                version = max(version, num(c[1]))
            elif c[0] == "≥" and num(c[2]) is not None:
                version = max(version, num(c[2]))
        elif t["cls"] in ("size", "limit"):
            other += 1
    for l in path["layouts"]:
        fs = [f for f in l["fields"] if f[1] != "rest"]
        if fs and l["cell"] in ("data", "body"):
            off, kind, ln = fs[-1]
            o = w.off_key(off)
            if isinstance(ln, int):
                o[-1] += ln
                if o[-1] == 0:
                    continue
            else:
                o.append(0)
            most[l["cell"]] = ("~".join(map(str, o)), w.NAMES.field(l["cell"], off) or off)
    out = ([T("version ≥ %d", "версия сети ≥ %d") % version] if version > 4 else []) + reach_text(most)
    if other:
        out.append(T("%d more on sizes and room", "ещё %d на размеры и место") % other)
    return out


def when(path, sizes=False):
    """The conditions a reader wants, in their order, with ACCEPT among them (`sizes`: those on sizes too: what a loop
    goes by)."""
    out = []
    for t in path["steps"]:
        if "event" in t:
            if t["event"] != "the state of COMMIT stays":
                out.append("**%s**" % t["event"])
        elif t["cls"] not in w.QUIET or sizes and t["cls"] == "size":
            s = cond(t["c"])
            out.append(s if "`" in s else "`%s`" % s)
    return list(dict.fromkeys(out))


def exit_number(p):
    """The exit code as the explorers show it: the VM ends with `~n` for the code `n`."""
    n = num(p["outcome"].get("exit"))
    return None if n is None else (-n - 1 if n < 0 else n)


def exit_text(p):
    n = exit_number(p)
    if n is not None:
        return str(n)
    e = p["outcome"].get("exit")
    return T("any", "любой") if tag(e) == "v" and e[1] in ("exit", "x") else "`%s`" % expr(e)


def data_text(p):
    ch = data_changes(p)
    if ch is None:
        return T("unchanged", "не меняются")
    return "<br>".join(change_text(c) for c in ch) or T("rewritten with the same fields", "записаны те же поля")


# the parts of a loop's state that say nothing to a reader
LOOP_NOISE = {"gas", "loaded", "steps", "loadedLibraries", "jumps", "libs", "chksgn", "freeGas", "fuel"}


def outcome_cells(p, names):
    o = p["outcome"]
    if p["kind"] == "commit":
        acts = "<br>".join(action_text(a) for a in o["actions"]) or T("none", "нет")
        extra = "".join("<br>%s `%s`" % (T("if", "если"), cond(norm(simplify(x)))) for x in o.get("extra", []))
        ex = exit_text(p) + extra
        if any(t.get("event") == "the state of COMMIT stays" for t in p["steps"]):
            ex += T("<br>kept by COMMIT, whatever happens later", "<br>сохранено COMMIT, что бы ни было дальше")
        return data_text(p), acts, ex
    if p["kind"] == "unmapped":
        return T("NOT MAPPED", "НЕ РАЗОБРАНО"), T("NOT MAPPED: ", "НЕ РАЗОБРАНО: ") + p["why"][:300], "?"
    # a loop: entered, or gone around once more
    args = ["%s := `%s`" % (a["name"], short(expr(a["new"]))) for a in o["args"][names.get((o["loop"], "head"), 0):]
            if a["new"] != ["v", a["name"]] and "actions" not in a and a["name"] not in LOOP_NOISE]
    acts = [x for a in o["args"] for x in a.get("actions", [])]
    word = T("again", "ещё раз") if p["kind"] == "again" else T("back to %s", "назад: %s") % names.get(o["loop"], o["loop"]) if p["kind"] == "outer" else T("goes on in %s", "дальше %s") % names.get(o["loop"], o["loop"])
    return word + ("" if not args else T(" with ", ", где ") + ", ".join(args)), \
        "<br>".join(action_text(a) for a in acts) or T("none so far", "пока нет"), ""


def table(m, paths, names, first=None):
    out = ["| %s |" % " | ".join([first or T("path", "путь"), T("when", "когда"), T("data", "данные"), T("actions", "действия"),
                                  T("exit code", "код"), T("flags", "внимание")]), "|---|---|---|---|---|---|"]
    for p in paths:
        with In(p):
            x = "; ".join(when(p, bool(first))) or T("always", "всегда")
            n = needs(p) if not first else []
            if n:
                x += "<br><sub>%s</sub>" % (T("needs %s", "нужно: %s") % ", ".join(n))
            data, acts, ex = outcome_cells(p, names)
            fl = flags_of(m, p) if not first else []
            if not first and is_external(m) and p["kind"] == "commit" and not accepts(p):
                ex += T("<br>no ACCEPT: the message is dropped, nothing happens", "<br>нет ACCEPT: сообщение отброшено, ничего не происходит")
            out.append("| %s | %s | %s | %s | %s | %s |" % (
                label(p), esc(x), esc(data), esc(acts), esc(ex), esc("<br>".join("⚑ " + f for f in fl))))
    return out


def signature(p):
    """A path without its version: the same path of two versions."""
    c = tuple((t.get("event") or key(t["c"])) for t in p["steps"] if t.get("cls") not in ("version", "env", "width", "size", "limit"))
    o = p["outcome"]
    return key([p["kind"], c, o.get("exit"), o.get("data"), [{k: v for k, v in a.items() if k != "raw"} for a in o.get("actions", [])],
                re.sub(r"\.n\d+\b", "", str([a["new"] for a in o.get("args", [])]))])


# ---- the runs that fail ----------------------------------------------------------------------------

def exit_hint(n):
    if n in w.EXIT:
        return T(*w.EXIT[n])
    if n in w.EXIT_HINTS:
        return T("hint: ", "подсказка: ") + T(*w.EXIT_HINTS[n])
    return ""


def fails(m):
    """The ends that commit nothing: before ACCEPT and after it (or in a loop), by exit code."""
    before, after = {}, {}
    ps = [(p, False) for p in m["paths"]] + [(p, True) for l in m["loops"] for p in l["paths"]]
    for p, in_loop in ps:
        if p["kind"] != "fail" or exit_number(p) in (12, 13, 14):
            continue
        with In(p):
            n = exit_number(p)
            all_ = [t for t in conds(p) if t["cls"] != "width"]
            cs = [t for t in all_ if t["cls"] not in ("env", "version")]
            last = cond(cs[-1]["c"]) if cs else ""
            if n is not None and n <= 10:
                # the VM's own exceptions: the condition that says it, if the last one does
                t = all_[-1] if all_ else None
                if t and t["cls"] == "env":
                    last = T("`c7` of a shape the network never gives", "`c7` такого вида, какого сеть не даёт")
                elif t and (t["cls"] in ("size", "limit", "end") or t["cls"] == "version" and n == 6):
                    last = cond(t["c"])
                else:
                    last = ""
            code = exit_text(p)
            paid = in_loop or any(t.get("event") in ("ACCEPT", "SETGASLIMIT") for t in p["steps"])
            op = p.get("op")
            (after if paid else before).setdefault(code, {}).setdefault(short(last, 240), set()).add(op)
    return before, after


def fails_table(d):
    out = ["| %s | %s | %s |" % (T("exit code", "код"), T("what it means", "что значит"), T("the last condition", "последнее условие")), "|---|---|---|"]
    for code in sorted(d, key=lambda c: (not c.isdigit(), int(c) if c.isdigit() else 0, c)):
        cs = []
        for c, ops in d[code].items():
            if not c:
                continue
            named = [w.op_number(o) for o in sorted(o for o in ops if o is not None)]
            cs.append(("" if not c else c if "`" in c else "`%s`" % c) + (" (op %s)" % ", ".join(named) if named and None not in ops else ""))
        out.append("| %s | %s | %s |" % (esc(code), esc(exit_hint(int(code)) if code.isdigit() else ""), esc("<br>".join(c for c in dict.fromkeys(cs) if c))))
    return out + [""]


# ---- the data -------------------------------------------------------------------------------------

def data_table(maps):
    """What the contract stores: the fields as the code reads them, and what the paths do with each."""
    use = {}

    def note(cell, off, s):
        l = use.setdefault((cell, off), [])
        if s not in l:
            l.append(s)
    commits = 0
    whole = False
    for k, m in maps.items():
        for p0 in m["paths"]:
            if p0["kind"] == "fail":
                continue
            with In(p0):
                for p, rounds in ends_through(m, p0):
                    if p["kind"] != "commit" or k.startswith("ext") and not accepts(p, rounds):
                        continue
                    commits += 1
                    for t in conds(p):
                        c = t["c"]
                        for x in walk(c):
                            if x[0:1] == ["sig"] and tag(x[3]) == "f" and str(x[3][1]).startswith("data"):
                                note(x[3][1], x[3][2], T("the key that signatures are checked with", "ключ, которым проверяются подписи"))
                        if c[0] == "=" and w.SENDER in c[1:3]:
                            x = c[2] if c[1] == w.SENDER else c[1]
                            if tag(x) == "f" and str(x[1]).startswith("data"):
                                note(x[1], x[2], T("has rights: the sender is compared with it", "даёт права: с ним сравнивается отправитель"))
                    for nm, ln, t, old in data_changes(p) or []:
                        if old is None or old[0] != "f":
                            whole = whole or nm == "data"
                            continue
                        if tag(t) == "+" and is_field(t[1], old) and num(t[2]) == 1:
                            same = any(c["c"][0] == "=" and any(is_field(x, old) for x in c["c"][1:3]) and any(
                                tag(x) == "f" and x[1] == "body" for x in c["c"][1:3]) for c in conds(p))
                            note("data", old[2], T("a counter: the message must name its value, then it grows by 1 (a message cannot be used twice)",
                                                   "счётчик: сообщение должно назвать его значение, затем он растёт на 1 (сообщение нельзя повторить)") if same else
                                 T("a counter: grows by 1", "счётчик: растёт на 1"))
                        note("data", old[2], T("changed on %s", "меняется: %s") % label(p0))
                    for i, r in enumerate((p["outcome"]["data"][2] if tag(p["outcome"].get("data")) == "cell" and not p.get("optional") else [])):
                        if tag(r) != "refs" and r != ["c", "data^%d" % i]:
                            note("data^%d" % i, "", T("changed on %s", "меняется: %s") % label(p0))
    if not w.NAMES.data:
        return [T("The code reads nothing of its data on the paths that go through.", "На проходящих путях код не читает своих данных."), ""]
    out = ["| %s | %s | %s |" % (T("field", "поле"), T("what it is", "что это"), T("what the contract does with it", "что с ним делает контракт")), "|---|---|---|"]
    word = T("changed on ", "меняется: ")
    for cell, off, kind, ln in w.NAMES.data:
        us = use.get((cell, off), [])
        ch = [u[len(word):] for u in us if u.startswith(word)]
        us = [u for u in us if not u.startswith(word)]
        cell_changes = [u[len(word):] for u in use.get((cell, ""), []) if u.startswith(word)]
        us.append(word + (ranges(ch) if len(ch) < commits else T("every path", "на каждом пути")) if ch else T("no path changes it", "не меняется ни на одном пути") if not cell_changes and not whole else
                  T("its cell is replaced on ", "его ячейка заменяется: ") + ranges(cell_changes))
        out.append("| `%s` | %s | %s |" % (w.NAMES.field(cell, off), w.kind_words(kind, ln), "; ".join(us)))
    refs = sorted({c for c in w.NAMES.fields if c.startswith("data^")} | {c for c, o in use if o == ""})
    for c in refs:
        ch = [u[len(word):] for u in use.get((c, ""), [])]
        out.append("| `%s` | %s | %s |" % (w.cell_name(c)[5:], T("a cell", "ячейка"), word + ranges(ch) if ch else T("no path changes it", "не меняется ни на одном пути")))
    return out + [""]


def messages_table(table_):
    rows = []
    for k, op, fields, ps in table_:
        if op is None and not fields:
            continue
        nm = "—" if op is None else "`%s`" % w.op_number(op)
        std = "" if op not in w.OPS else T("looks like `%s` of %s", "похоже на `%s` из %s") % w.OPS[op][:2]
        fs = ", ".join("`%s` (%s)" % (n, w.kind_words(kd, ln)) for n, o, kd, ln in fields) or "—"
        rows.append("| %s | %s | %s | %s |" % (T({"ext": "external", "int": "internal"}.get(k, k), {"ext": "внешнее", "int": "внутреннее"}.get(k, k)), nm, std, fs))
    if not rows:
        return []
    return ["| %s | op | %s | %s |" % (T("message", "сообщение"), T("hint", "подсказка"), T("what the code reads of it, as `msg.…`", "что код из него читает, как `msg.…`")), "|---|---|---|---|"] + rows + [""]


def leaves(maps):
    """What can leave the account, what can change the code."""
    sends, codes, lists = {}, {}, {}
    for k, m in maps.items():
        for p0 in m["paths"]:
            if p0["kind"] == "fail":
                continue
            with In(p0):
                for p, rounds in ends_through(m, p0):
                    if p["kind"] == "commit" and k.startswith("ext") and not accepts(p, rounds):
                        continue
                    for a in p["outcome"].get("actions", []) + [x for _, r in rounds for x in round_actions(r)]:
                        if a["kind"] == "list" and not whole_list(a):
                            continue
                        d = {"send": sends, "setcode": codes, "setlibcode": codes, "changelib": codes, "list": lists}.get(a["kind"])
                        if d is not None:
                            e = d.setdefault((action_words(a, "§"), "; ".join(who(p))), ([], []))
                            e[0].append(amount_of(a) or "")
                            e[1].append(k[:3] + "." + label(p0))
    holes = any(p["kind"] == "unmapped" for m in maps.values() for p in all_paths(m))
    out = ["**%s**" % T("What can leave the account", "Что может уйти со счёта"), ""]

    def lines(d):
        return ["- %s — %s %s" % (with_amounts(a, vals), wh, places(ps)) for (a, wh), (vals, ps) in d.items()]
    out += lines(sends) or ["- " + (T("Nothing on the paths mapped.", "На разобранных путях — ничего.") if holes or lists else T("Nothing: no path sends a message.", "Ничего: ни один путь не отправляет сообщений."))]
    out += lines(lists)
    out += ["", "**%s**" % T("What can change the code", "Что может изменить код"), ""]
    out += lines(codes) or ["- " + (T("No path mapped changes it.", "Ни один разобранный путь его не меняет.") if holes or lists else
                                    T("Nothing: no path changes the code or the libraries.", "Ничего: ни один путь не меняет код и библиотеки."))]
    if lists:
        out.append("- " + T("The action list taken from the message can hold anything the network allows, a change of the code too.",
                            "Список действий, взятый из сообщения, может содержать всё, что допускает сеть, и смену кода тоже."))
    return out + [""]


# ---- the page ------------------------------------------------------------------------------------

def taken_by_runs(m, runs):
    """Which paths of a map a run built for them took (`contract-map --runs`)."""
    k = m["namespace"].split(".")[-1]
    if not runs or k not in runs:
        return []
    ps = [p for p in m["paths"] if p["kind"] != "fail"]
    yes = {r["path"] for r in runs[k] if r["commits"] and r["same"] and r["path"] in r["on"]}
    hit = [label(p) for i, p in enumerate(ps) if i + 1 in yes]
    miss = [label(p) for i, p in enumerate(ps) if i + 1 not in yes]
    out = [T("Checked by runs of the model, made to measure: a run takes %s.", "Проверено запусками модели, построенными по условиям путей: есть запуск для %s.") % (
        ranges(hit) or T("none of them", "ни одного"))]
    if miss:
        out[0] += T(" None was found for %s: it may need more than the page says, or never happen.", " Не найден для %s: ему может быть нужно больше, чем сказано на странице, или он не случается.") % ranges(miss)
    return out + [""]


def markdown(j, title, source, lang="en", abi=None, data=None, runs=None):
    """The page and its flags. `data`: the file that says what is known of the data, if one was given; `runs`: what the runs
    built for the paths did (`contract-map --runs`)."""
    w.LANG = lang
    w.NAMES = w.Names()
    maps = {m["namespace"].split(".")[-1]: m for m in j["maps"]}
    for m in maps.values():
        for l in m["loops"]:
            for i, p in enumerate(p for p in l["paths"] if p["kind"] != "fail"):
                p["constructor"] = "%s.%d" % (l["name"], i + 1)
    for m in maps.values():
        for p in all_paths(m):
            prepare(p)
            for l in p["layouts"]:
                if l["cell"] != "body":
                    w.NAMES.see(l)
    msgs = name_args(maps)
    if abi:
        abi_names(abi, maps, msgs)
    w.NAMES.finish()
    std = {"propext", "Classical.choice", "Quot.sound"}
    bad = [m["theorem"] for m in maps.values() if not set(m["axioms"]) <= std]
    unmapped = [(k, p) for k, m in maps.items() for p in all_paths(m) if p["kind"] == "unmapped"]
    npaths = sum(1 for m in maps.values() for p in m["paths"] if p["kind"] != "fail")
    # the versions of the network below 4, where they have the same paths
    parts = {}
    for k in KINDS:
        new, old = maps.get(k), maps.get(k + "Old")
        if new and old and sorted(signature(p) for p in new["paths"] if p["kind"] != "fail") == sorted(
                signature(p) for p in old["paths"] if p["kind"] != "fail"):
            parts[k] = [(new, "")]
        else:
            parts[k] = [(new, T("Network version 4 and later. ", "Версия сети 4 и новее. "))] * bool(new) + \
                [(old, T("Network version below 4 (before 2023). ", "Версия сети ниже 4 (до 2023 года). "))] * bool(old)
    main = {k: v for k, v in maps.items() if not (k.endswith("Old") and k[:-3] in maps)}
    allflags = []
    for k in KINDS:
        for m, note in parts[k]:
            for p in m["paths"]:
                if p["kind"] != "fail":
                    for f in flags_of(m, p):
                        allflags.append((f, k if not note or m is maps.get(k) else k + "Old", label(p)))
            _, after = fails(m)
            n = sum(len(v) for v in after.values())
            if n:
                allflags.append((T("%d ways to fail after the gas was accepted: the contract pays, nothing is kept", "способов упасть после приёма газа: %d — контракт платит, ничего не сохраняется") % n,
                                 k if m is maps.get(k) else k + "Old", ""))

    out = ["# %s: %s" % (title, T("what the contract does", "что делает контракт")), "",
           T("Made from the bytecode alone (`%s`): no source, no author's description. A machine-checked proof (Lean 4) says that "
             "**no other behaviour exists**: every run that changes anything is one of the %d listed below%s.",
             "Построено только по байткоду (`%s`), без исходника и описаний автора. Проверенное машиной доказательство (Lean 4) говорит, что "
             "**другого поведения нет**: любой запуск, который что-то меняет, — один из %d перечисленных ниже%s.") % (
                 source, npaths, T(", but for %d places not mapped", ", кроме %d неразобранных мест") % len(unmapped) if unmapped else ""), ""]
    limits = []
    if data:
        limits.append(T("only from data as `%s` describes it", "только для данных, как их описывает `%s`") % data)
    missing = [k for k in KINDS + [k + "Old" for k in KINDS] if k not in maps]
    if missing:
        names = {"": T("network version 4 and later", "версия сети 4 и новее"), "Old": T("network version below 4", "версия сети ниже 4")}
        limits.append(T("not looked at: ", "не рассмотрено: ") + ", ".join(
            "%s (%s)" % (kind_name(k[:-3] if k.endswith("Old") else k).lower(), names["Old" if k.endswith("Old") else ""]) for k in missing))
    if limits:
        out += [T("**The limits of this page**: ", "**Границы этой страницы**: ") + "; ".join(limits) + ".", ""]
    out += answers.answers(sys.modules[__name__], main, len(dict.fromkeys(f for f, _, _ in allflags)))
    out += ["## " + T("In short", "Коротко"), ""]
    out += ["### " + T("What it stores", "Что хранит"), ""] + data_table(main)
    out += ["### " + T("Who can do what", "Кто что может"), ""] + summary(main)
    out += ["### " + T("Money and code", "Деньги и код"), ""] + leaves(main)
    out += ["### " + T("What to look at", "На что обратить внимание"), ""]
    if allflags:
        by = {}
        for f, k, p in allflags:
            by.setdefault(f, []).append((k + "." + p) if p else k)
        out += ["- ⚑ %s %s" % (f, places(ps)) for f, ps in by.items()]
        out += ["", T("These marks are made by simple rules, they are not findings: a wallet is meant to send money.",
                      "Метки ставят простые правила, это не находки: кошелёк и должен отправлять деньги.")]
    else:
        out += [T("Nothing the rules look for.", "Ничего из того, что ищут правила.")]
    out.append("")
    t = messages_table(msgs)
    if t:
        out += ["### " + T("Messages it understands", "Какие сообщения понимает"), ""] + t
        out += [T("Hints and names such as `amount` come from the standards by the op code; the code itself has only numbers and widths. "
                  "`arg1`, `arg2`, …: fields no standard names.",
                  "Подсказки и имена вроде `amount` взяты из стандартов по коду операции; в самом коде только числа и ширины. "
                  "`arg1`, `arg2`, …: поля, которых нет в стандартах."), ""]
    out += ["## " + T("Exactly", "Точно"), "",
            T("A row is a path: when the conditions hold, the run ends with this data, these actions and this exit code. "
              "`sender`: the account the message came from; `msg.…`: a field of the message; `field0`, …: the data before the run; "
              "`hash(…)`: the hash of a cell; `cell1`, …: a cell the code took out of a dictionary or loaded in a way the map does not "
              "follow (it may be any); exit code 0 or 1: a normal end.",
              "Строка — путь: если условия выполнены, запуск кончается такими данными, действиями и кодом. "
              "`sender` — счёт, с которого пришло сообщение; `msg.…` — поле сообщения; `field0`, … — данные до запуска; "
              "`hash(…)` — хеш ячейки; `cell1`, … — ячейка из словаря или загруженная так, что карта не следит, откуда она "
              "(может быть любой); код 0 или 1 — нормальное завершение."), ""]
    for k in KINDS:
        if not parts[k]:
            continue
        out += ["### " + kind_name(k), ""]
        for m, note in parts[k]:
            commits = [p for p in m["paths"] if p["kind"] != "fail"]
            names = {l["name"]: T("loop %d", "цикл %d") % (i + 1) if any(p["kind"] in ("again", "outer") for p in l["paths"]) else T("part %d", "часть %d") % (i + 1)
                     for i, l in enumerate(m["loops"])}
            # (what a loop does not change is known by where it is entered)
            names.update({(l["name"], "head"): l["nparams"] for l in m["loops"]})
            if note:
                out += ["**%s**" % note.strip(), ""]
            out += table(m, commits, names) + [""] if commits else [T("No run commits.", "Ни один запуск ничего не сохраняет."), ""]
            out += taken_by_runs(m, runs)
            for l in m["loops"]:
                pos = re.sub(r"TvmLean\.\S*\.code", "code", l["pos"])
                out += ["**%s** (%s)." % (names[l["name"]].capitalize(), T("at %s; its state: %s", "место: %s; состояние: %s") % (
                    pos, ", ".join("`%s`" % x for x in l["params"][l["nparams"]:] if x not in LOOP_NOISE) or T("nothing", "ничего"))), ""]
                out += table(m, [p for p in l["paths"] if p["kind"] != "fail"], names, T("case", "случай")) + [""]
            before, after = fails(m)
            if after:
                out += [T("⚑ **Failures after the gas was accepted** (or in a loop): the contract pays for the gas, nothing is kept, so the same "
                          "external message can come again.", "⚑ **Отказы после приёма газа** (или в цикле): газ оплачивает контракт, ничего не сохраняется, "
                          "поэтому то же внешнее сообщение может прийти снова."), ""] + fails_table(after)
            if before:
                out += ["<details><summary>%s</summary>" % T("When a run fails and nothing changes", "Когда запуск отказывает и ничего не меняется"), ""] + \
                    fails_table(before) + ["</details>", ""]
    out += ["## " + T("What is not covered", "Чего здесь нет"), ""]
    out += ["- " + x for x in not_covered(unmapped, bad)] + [""]
    out += ["## " + T("The theorem", "Теорема"), "",
            T("Checked by the kernel of Lean; axioms: %s.", "Проверено ядром Lean; аксиомы: %s.") % (
                T("only the standard three", "только три стандартные") if not bad else ", ".join(bad)), "",
            "| %s | %s | %s | %s |" % (T("runs", "запуски"), T("theorem", "теорема"), T("paths", "путей"), T("steps", "шагов")), "|---|---|---|---|"]
    for k, m in maps.items():
        out.append("| %s | `%s` | %d | %d |" % (k, m["theorem"], sum(1 for p in m["paths"] if p["kind"] != "fail"), m["steps"]))
    return "\n".join(out) + "\n", allflags


def not_covered(unmapped, bad):
    out = [T("**Places not mapped**, %d: ", "**Неразобранные места**, %d: ") % len(unmapped) + "; ".join(
        "%s.%s: %s" % (k, label(p), p["why"][:200]) for k, p in unmapped)] if unmapped else []
    out += [
        T("Whether the actions then succeed: the map ends with the list of actions; a message may still not leave (too little money, a wrong "
          "address), and then the changes of the data are undone or not by the rules of the action phase.",
          "Удались ли действия: карта кончается списком действий; сообщение может не уйти (не хватило денег, плохой адрес), и тогда изменения "
          "данных отменяются или нет по правилам фазы действий."),
        T("Gas: a run listed as possible may still run out of gas. Out of gas is not listed among the failures.",
          "Газ: возможный по карте запуск может не уложиться в газ. Нехватка газа среди отказов не перечислена."),
        T("The other contracts it talks to, and what the network's settings hold.", "Другие контракты, с которыми он говорит, и настройки сети."),
        T("Get-methods.", "Get-методы."),
        T("That a path happens: a row says what a run needs, not that such a run exists.", "Что путь случается: строка говорит, что нужно запуску, а не что такой запуск бывает."),
        T("The runs that fail are listed as the exploration met them; the theorem is about the runs that keep something.",
          "Отказы перечислены так, как их встретил разбор; теорема — о запусках, которые что-то сохраняют."),
        T("The words of this page are a reading of the theorem's terms; the JSON file next to it has both. The sender, the value, the balance and the "
          "time are not a reading: in the theorem they are those of the transaction.",
          "Слова этой страницы — прочтение термов теоремы; в файле JSON рядом есть и то и другое. Отправитель, сумма, баланс и время — не прочтение: "
          "в теореме это поля самой транзакции."),
    ]
    return out


# ---- the names of an ABI (Tolk .abi.json) ----------------------------------------------------------

def abi_names(abi, maps, msgs):
    """The names of a Tolk ABI for the fields of the data, in their order, and of the messages by their op code."""
    types, decls = abi["unique_types"], {d["ty_idx"]: d for d in abi["declarations"] if d["kind"] == "struct"}
    st = decls.get(abi.get("storage", {}).get("storage_ty_idx"))
    offs = sorted((o for o, (k, _) in w.NAMES.fields.get("data", {}).items() if k != "rest" and not k.startswith("=")), key=w.off_key)
    names = [f["name"] for f in st["fields"] if types[f["ty_idx"]]["kind"] != "cellOf"] if st else []
    for o, n in zip(offs, names):
        w.NAMES.given[("data", o)] = n
    by = {}
    for x in abi.get("incoming_messages", []) + abi.get("incoming_external", []):
        d = decls.get(x.get("body_ty_idx"))
        if d and "prefix" in d and d["prefix"]["prefix_len"] == 32:
            by[d["prefix"]["prefix_num"]] = d
    for i, (k, op, fields, ps) in enumerate(msgs):
        if op in by:
            w.OPS.setdefault(op, (by[op]["name"], "ABI", []))
            for (n, o, kd, ln), f in zip(fields, by[op]["fields"]):
                for p in ps:
                    p["arg_names"][o] = f["name"]
            msgs[i] = (k, op, [(ps[0]["arg_names"].get(o, n), o, kd, ln) for n, o, kd, ln in fields], ps)

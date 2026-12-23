"""The behaviour map as a page for people: from the JSON of `#contract_map_json`
(TvmLean/Proofs/Check/MapReport.lean) to Markdown, with flags. The flags are heuristics over the words of the map:
no proof; what the theorem says is the inductive `Path` of each kind of run, named on the page."""
from __future__ import annotations

import re

KIND_NAMES = {
    "ext": "External message", "int": "Internal message", "tt": "Tick-tock",
}
# conditions a reader does not need one by one: what a run needs to get through (the message is long
# enough, a new cell fits, `c7` has the shape the compute phase gives it), the data as given
QUIET = {"size", "limit", "env", "def", "shape", "version"}


# ---- the paths of a map, loops followed ----------------------------------------------------------

def conds(path):
    return [t for t in path["trail"] if "event" not in t]


def positive(path, cls):
    """The conditions of a class that hold as an equality or a truth on the path."""
    return [t for t in conds(path) if t["class"] == cls and t["eq"]]


def loops_of(m):
    return {l["name"]: l for l in m["loops"]}


def ends_through(m, path, seen=()):
    """The ends a path reaches: itself, or, if it goes on into a loop, the ends of the loop, each with the
    conditions of the path before it; and what each iteration does."""
    if path["kind"] not in ("loop",):
        return [(path, [])]
    name = path["outcome"]["loop"]
    if name in seen or name not in loops_of(m):
        return [(path, [])]
    loop = loops_of(m)[name]
    rounds = [p for p in loop["paths"] if p["kind"] == "again"]
    out = []
    for p in loop["paths"]:
        if p["kind"] in ("again", "fail"):
            continue
        for end, more in ends_through(m, p, seen + (name,)):
            q = dict(end)
            q["trail"] = path["trail"] + end["trail"]
            out.append((q, [(name, r) for r in rounds] + more))
    return out


def round_actions(r):
    for a in r["outcome"].get("args", []):
        if "actions" in a:
            return [x for x in a["actions"] if x["kind"] != "list"]
    return []


# ---- the flags -----------------------------------------------------------------------------------

def mode_flags(actions):
    out = []
    for a in actions:
        if a["kind"] == "send":
            v = a.get("modeValue")
            if v is None:
                out.append("the message (or the data) chooses the send mode: `%s`" % a["mode"])
            else:
                if v & 128:
                    out.append("send mode %d carries the whole balance (128)" % v)
                if v & 32:
                    out.append("send mode %d destroys the account when its balance is 0 (32)" % v)
        elif a["kind"] == "setcode":
            out.append("SETCODE: the code is replaced by `%s`" % dict(a["fields"]).get("code", "?"))
        elif a["kind"] in ("setlibcode", "changelib"):
            out.append("%s: the account's public libraries change" % a["kind"].upper())
    return out


def changed_fields(o):
    if o.get("dataUnchanged", True):
        return []
    ch = [f["name"] for f in o.get("dataFields", []) if f["changed"]]
    return ch or ["the data"]


def is_external(m):
    return m["namespace"].split(".")[-1].startswith("ext")


def accepts(end, rounds=()):
    """Whether the path pays for its gas: an external message without it is dropped, whatever the run commits."""
    trails = [end["trail"]] + [r["trail"] for _, r in rounds]
    return any(t.get("event") in ("ACCEPT", "SETGASLIMIT") for ts in trails for t in ts)


def flags_of(m, path):
    """The flags of a path that commits (heuristics)."""
    out = []
    for end, rounds in ends_through(m, path):
        if is_external(m) and end["kind"] == "commit" and not accepts(end, rounds):
            continue
        o = end["outcome"]
        acts = [a for a in o.get("actions", []) if a["kind"] != "list"]
        racts = [a for _, r in rounds for a in round_actions(r)]
        authorized = positive(end, "sender") or positive(end, "signature")
        does = []
        ch = changed_fields(o) if end["kind"] == "commit" else []
        if ch:
            does.append("changes " + ", ".join(ch))
        if acts or racts:
            does.append("emits actions (" + ", ".join(sorted({a["kind"] for a in acts + racts})) + ")")
        if end["kind"] == "unmapped":
            out.append("NOT MAPPED from here on: %s" % end["why"][:200])
        elif does and not authorized:
            out.append("%s with no condition on the sender or a signature" % " and ".join(does))
        out += mode_flags(acts + racts)
    # ACCEPT before the first check of rights
    for i, t in enumerate(path["trail"]):
        if t.get("event") == "ACCEPT":
            before = [c for c in path["trail"][:i] if c.get("eq") and c.get("class") in ("sender", "signature")]
            if not before:
                out.append("ACCEPT before any condition on the sender or a signature")
            break
    return list(dict.fromkeys(out))


# ---- words ---------------------------------------------------------------------------------------

def esc(s):
    return s.replace("|", "\\|").replace("\n", " ")


def about_end(t):
    """A condition that a part of the message is (or is not) at its end: the contract's choice, not a need."""
    return t["class"] == "size" and re.search(r"at its end|has bits|references$|has no references", t["text"]) \
        and "data" not in t["text"]


def needs(path, sizes=True):
    """The quiet conditions in short: the version, how many bits each slice must have, how many others."""
    most, other, version = {}, 0, 0
    for t in conds(path):
        v = re.fullmatch(r"(\d+) ≤ gv", t["text"])
        if v:
            version = max(version, int(v[1]))
        if about_end(t) or t["class"] == "size" and not sizes:
            continue
        if t["class"] == "size" and "bits" in t:
            most[t["of"]] = max(most.get(t["of"], 0), t["bits"])
        elif t["class"] in ("size", "limit"):
            other += 1
    out = (["version ≥ %d" % version] if version > 4 else []) + ["%s ≥ %d bits" % (k, v) for k, v in most.items()]
    if other:
        out.append("%d more on sizes and room" % other)
    return out


def when(path, base, sizes=False):
    """The conditions a reader wants, in their order, with ACCEPT among them (`sizes`: those on sizes too: what a loop
    goes by)."""
    out = []
    for t in path["trail"]:
        if "event" in t:
            out.append("**%s**" % t["event"])
        elif t["class"] not in QUIET or about_end(t) or (sizes and t["class"] == "size") or (
                t["class"] == "version" and t["text"] not in base and not re.fullmatch(r"\d+ ≤ gv", t["text"])):
            out.append("`%s`" % t["text"])
    return out


def action_text(a):
    if a["kind"] == "list":
        return "the actions before (`%s`)" % dict(a["fields"]).get("from", "?")
    f = ", ".join("%s `%s`" % (k, v) for k, v in a["fields"] if v != "")
    mode = "" if not a["mode"] else " mode `%s`" % a["mode"]
    return "**%s**%s: %s" % (a["kind"], mode, f)


def data_text(o):
    if o.get("dataUnchanged"):
        return "unchanged"
    ch = [f for f in o.get("dataFields", []) if f["changed"]]
    if ch:
        return "<br>".join("%s := `%s`" % (f["name"], f["new"]) for f in ch)
    if o.get("dataFields"):
        return "rewritten with the same fields"
    return "`%s`" % o.get("data", "?")


def exit_text(o):
    """The exit code as the explorers show it: the VM ends with `~n` for the code `n`."""
    e = o.get("exit", "?")
    return str(-int(e) - 1) if re.fullmatch(r"-\d+", e) else e


def outcome_cells(p, names):
    o = p["outcome"]
    if p["kind"] == "commit":
        acts = "<br>".join(action_text(a) for a in o["actions"]) or "none"
        extra = "".join("<br>if `%s`" % x for x in o.get("extra", []))
        return data_text(o), acts, exit_text(o) + extra
    if p["kind"] == "unmapped":
        return "NOT MAPPED", "NOT MAPPED: " + p["why"][:300], "?"
    # a loop: entered, or gone around once more
    args = ["%s := `%s`" % (a["name"], a["new"]) for a in o["args"] if a["name"] != a["new"] and "actions" not in a]
    acts = [x for a in o["args"] for x in a.get("actions", [])]
    word = "again" if p["kind"] == "again" else "goes on in %s" % names.get(o["loop"], o["loop"])
    return word + ("" if not args else " with " + ", ".join(args)), \
        "<br>".join(action_text(a) for a in acts) or "none so far", ""


def table(m, paths, base, names, first="path"):
    out = ["| %s | when | data | actions | exit code | flags |" % first, "|---|---|---|---|---|---|"]
    for p in paths:
        w = "; ".join(when(p, base, first == "case")) or "always"
        n = needs(p, first != "case")
        if n:
            w += "<br><sub>needs %s</sub>" % ", ".join(n)
        data, acts, ex = outcome_cells(p, names)
        fl = flags_of(m, p) if first == "path" else []
        if first == "path" and is_external(m) and p["kind"] == "commit" and not accepts(p):
            ex += "<br>no ACCEPT: the message is dropped, nothing happens"
        out.append("| %s | %s | %s | %s | %s | %s |" % (
            p["constructor"].split(".")[-1], esc(w), esc(data), esc(acts), esc(ex), esc("<br>".join("⚑ " + f for f in fl))))
    return out


def signature(p):
    """A path without its version: the same path of two versions."""
    c = tuple((t.get("event") or t["text"]) for t in p["trail"] if t.get("class") not in ("version", "def", "env"))
    o = p["outcome"]
    return (p["kind"], c, o.get("exit"), o.get("data"), str([(a["kind"], a["mode"], a["fields"]) for a in o.get("actions", [])]),
            re.sub(r"\.n\d+\b", "", str([a["new"] for a in o.get("args", [])])))


def fails_table(m):
    """The ends that commit nothing, by exit code; those after ACCEPT one by one."""
    fails = [p for p in m["paths"] if p["kind"] == "fail"]
    for l in m["loops"]:
        fails += [dict(p, loop=l["name"]) for p in l["paths"] if p["kind"] == "fail"]
    gas = {"13"}
    accepted, codes = {}, {}
    for p in fails:
        code = exit_text(p["outcome"])
        if code in gas:
            continue
        cs = [t["text"] for t in conds(p) if t["class"] not in ("def", "env", "shape", "version")]
        key = (code, cs[-1] if cs else "always")
        after = "loop" in p or any(t.get("event") == "ACCEPT" for t in p["trail"])
        (accepted if after else codes).setdefault(key, 0)
        (accepted if after else codes)[key] += 1
    out = []
    if codes:
        by = {}
        for (code, c) in codes:
            by.setdefault(code, []).append(c)
        out += ["Before any ACCEPT:", "", "| exit code | the last condition |", "|---|---|"]
        for code in sorted(by, key=str):
            cs = list(dict.fromkeys(by[code]))
            out.append("| %s | %s%s |" % (esc(code), esc("<br>".join("`%s`" % c for c in cs[:8])),
                                          "" if len(cs) <= 8 else "<br>and %d more" % (len(cs) - 8)))
        out.append("")
    if accepted:
        out += ["⚑ After ACCEPT (or in a loop): the gas is paid by the contract and nothing is kept, so an external "
                "message can be sent again:", "", "| exit code | the last condition |", "|---|---|"]
        for (code, c) in accepted:
            out.append("| %s | `%s` |" % (esc(code), esc(c)))
        out.append("")
    return out, len(accepted)


# ---- the page ------------------------------------------------------------------------------------

def markdown(j, title, source, fields=None):
    """The page and its flags; `fields`: what the names of the data's fields stand for."""
    maps = {m["namespace"].split(".")[-1]: m for m in j["maps"]}
    out = ["# The behaviour map of %s" % title, "", "Code: `%s`." % source, ""]
    unmapped = [(k, p) for k, m in maps.items() for p in
                m["paths"] + [q for l in m["loops"] for q in l["paths"]] if p["kind"] == "unmapped"]
    std = {"propext", "Classical.choice", "Quot.sound"}
    bad = [m["theorem"] for m in maps.values() if not set(m["axioms"]) <= std]
    out += ["**What is proved.** For each kind of run below, the theorem named with it, checked by the kernel of Lean: "
            "every run of the code that commits (any message, balance, `c7`, gas, libraries; the data as given) is an "
            "instance of one of the listed paths, with the data and the actions of the row. "
            + ("**%d place(s) are not mapped**: there the row says where the run is and nothing of what it commits." % len(unmapped)
               if unmapped else "Every place of the code a run reaches is mapped.")
            + (" Axioms beyond the standard three: %s." % ", ".join(bad) if bad else " Axioms: the standard three."),
            "",
            "**What is not proved.** The words of the rows are a reading of the Lean terms (the JSON file has both). The "
            "flags ⚑ are heuristics. The runs that commit nothing are listed for information, the theorem is not about them. "
            "A row says what a run needs; that such a run exists is not claimed.", "",
            "`body[a:b]`: bits of the message's body, a number where compared or added; `msg`: the whole message; "
            "`data.x`: a field of the data before the run; exit code: 0 and 1 are normal.", ""]
    if fields:
        out += ["The data, as the code reads it: " + "; ".join("`%s`: %s" % kv for kv in fields.items()) + ".", ""]
    allflags = []
    for key in ["ext", "int", "tt"]:
        new, old = maps.get(key), maps.get(key + "Old")
        if not new and not old:
            continue
        out += ["## %s" % KIND_NAMES[key], ""]
        parts = []
        if new and old:
            sn = [signature(p) for p in new["paths"] if p["kind"] != "fail"]
            so = [signature(p) for p in old["paths"] if p["kind"] != "fail"]
            if sorted(map(str, sn)) == sorted(map(str, so)):
                parts = [(new, "Every global version (the runs below version 4 have the same paths: `%s`)." % old["theorem"])]
        if not parts:
            parts = ([(new, "Global version from 4.")] if new else []) + ([(old, "Global version below 4.")] if old else [])
        for m, note in parts:
            commits = [p for p in m["paths"] if p["kind"] != "fail"]
            names = {l["name"]: "L%d" % (i + 1) for i, l in enumerate(m["loops"])}
            is_loop = {l["name"]: any(p["kind"] == "again" for p in l["paths"]) for l in m["loops"]}
            out += ["%s Theorem `%s` over `%s`: %d path(s) that commit." % (note, m["theorem"], m["inductive"], len(commits)), ""]
            base = {"4 ≤ gv", "gv < 4"}
            if not m["flat"]:
                out += ["More paths than `map.maxPaths`: they are not written out one by one. The run goes from the first table on "
                        "into the parts below, each a predicate of its own.", ""]
            if commits:
                out += table(m, commits, base, names) + [""]
            else:
                out += ["No run commits.", ""]
            for l in m["loops"]:
                word = "**Loop %s**, at %s: its state %s; every round and every way out:" if is_loop[l["name"]] else \
                    "**Part %s**, from %s: over %s:"
                out += [word % (names[l["name"]], re.sub(r"TvmLean\.\S*\.code", "code", l["pos"]), ", ".join("`%s`" % x for x in l["params"])), ""]
                out += table(m, [p for p in l["paths"] if p["kind"] != "fail"], base, names, "case") + [""]
            for p in commits:
                for f in flags_of(m, p):
                    allflags.append((KIND_NAMES[key] + ("" if m is new else " (version below 4)"), p["constructor"].split(".")[-1], f))
            ft, n = fails_table(m)
            if n:
                allflags.append((KIND_NAMES[key] + ("" if m is new else " (version below 4)"), "—",
                                 "%d way(s) to fail after ACCEPT: gas paid, nothing kept" % n))
            if ft:
                out += ["<details><summary>Runs that commit nothing (not in the theorem; out of gas left out)</summary>", ""] + ft + ["</details>", ""]
    head = ["## Flags (heuristics, not proofs)", ""]
    if allflags:
        head += ["| run | path | |", "|---|---|---|"] + ["| %s | %s | ⚑ %s |" % (a, b, esc(c)) for a, b, c in allflags]
    else:
        head += ["None."]
    if unmapped:
        head += ["", "Not mapped:", ""] + ["- %s, %s: %s" % (k, p["constructor"].split(".")[-1], p["why"][:300]) for k, p in unmapped]
    i = out.index("## " + next(KIND_NAMES[k] for k in ["ext", "int", "tt"] if k in maps or k + "Old" in maps))
    return "\n".join(out[:i] + head + [""] + out[i:]) + "\n", allflags


# ---- the fields of data that nothing describes: the ranges of bits the code reads ------------------

RAW = ("raw", "dataRaw", "actionsRaw", "continues", "constructor", "pos", "why")


def words(x, f):
    """The map with `f` applied to its words, the Lean terms as they are."""
    if isinstance(x, dict):
        return {k: (v if k in RAW else words(v, f)) for k, v in x.items()}
    if isinstance(x, list):
        return [words(v, f) for v in x]
    return f(x) if isinstance(x, str) else x


def common_ends(a, b):
    def ends(x):
        out, n = [], 0
        for l in x:
            if l is None:
                break
            n += l
            out.append(n)
        return out
    ea, eb = ends(a), ends(b)
    return [(i + 1, eb.index(n) + 1) for i, n in enumerate(ea) if n in eb]


def align(old, new):
    """The new fields next to the old ones they are in the place of (as `alignFields` in MapReport.lean)."""
    front = common_ends([l for _, l in old], [l for _, l in new])
    back = [(len(old) - i, len(new) - k) for i, k in common_ends([l for _, l in old][::-1], [l for _, l in new][::-1])][::-1]
    f = front[-1] if front else (0, 0)
    cuts = front + [c for c in back if c[0] >= f[0] and c[1] >= f[1]] + [(len(old), len(new))]
    out, a = [], (0, 0)
    for i, k in cuts:
        if (i, k) == a:
            continue
        n, t = [x for x, _ in old[a[0]:i]], [x for x, _ in new[a[1]:k]]
        out.append({"name": " ".join(n) or "(more)", "new": " ".join(t), "changed": n != t})
        a = (i, k)
    return out


def name_fields(j):
    """Names `data.field0`, ... for the ranges of the data the code reads, if they do not overlap: the map with them, and
    the ranges by name."""
    ranges = set()

    def see(s):
        for a, b in re.findall(r"\bdata\[(\d+):(\d+)\]", s):
            ranges.add((int(a), int(b)))
        return s
    words(j, see)
    rs = sorted(ranges)
    rs = [r for r in rs if not any(o != r and o[0] < r[1] and r[0] < o[1] for o in rs)]
    names = {r: "data.field%d" % i for i, r in enumerate(rs)}
    if not names:
        return j, {}
    addresses = set()

    def sub(s):
        for a, b in re.findall(r"\bdata\[(\d+):(\d+)\] is a standard address", s):
            addresses.add((int(a), int(b)))
        return re.sub(r"\bdata\[(\d+):(\d+)\]", lambda m: names.get((int(m[1]), int(m[2])), m[0]), s)
    j = words(j, sub)
    old, pos = [], 0
    for (a, b) in rs:
        if a > pos:
            old.append(("data[%d:%d]" % (pos, a), a - pos))
        old.append((names[(a, b)], b - a))
        pos = b
    for m in j["maps"]:
        for p in m["paths"] + [q for l in m["loops"] for q in l["paths"]]:
            o = p["outcome"]
            if p["kind"] == "commit" and not o.get("dataUnchanged") and not o.get("dataFields") and o.get("dataSegments"):
                o["dataFields"] = align(old, o["dataSegments"])
    return j, {n: "bits %d to %d%s" % (r[0], r[1], ", a standard address" if r in addresses else "") for r, n in names.items()}


# ---- the names of an ABI (Tolk .abi.json) ----------------------------------------------------------

def width(t):
    return {"bool": 1, "address": 267}.get(t["kind"], t.get("n") if t["kind"] in ("intN", "uintN", "bitsN") else None)


def abi_renames(abi):
    """From a Tolk ABI: the names of the storage's fields by position, and of each message its opcode, its name
    and the bit ranges of its fields (up to the first of a width that varies)."""
    types, decls = abi["unique_types"], {d["ty_idx"]: d for d in abi["declarations"] if d["kind"] == "struct"}
    st = decls.get(abi.get("storage", {}).get("storage_ty_idx"))
    storage = [f["name"] for f in st["fields"]] if st else []
    msgs = {}
    for x in abi.get("incoming_messages", []) + abi.get("incoming_external", []):
        d = decls.get(x.get("body_ty_idx"))
        if not d or "prefix" not in d:
            continue
        pos, fields = d["prefix"]["prefix_len"], {}
        for f in d["fields"]:
            w = width(types[f["ty_idx"]])
            if w is None:
                break
            fields["body[%d:%d]" % (pos, pos + w)] = "body.%s" % f["name"]
            if w == 267:
                fields["address at body[%d:]" % pos] = "body.%s" % f["name"]
            pos += w
        n = d["prefix"]["prefix_len"]
        op = "x{%0*x}" % (n // 4, d["prefix"]["prefix_num"]) if n % 4 == 0 and n >= 8 else None
        msgs[op] = (d["name"], fields)
    return storage, msgs


def rename(j, fields, abi):
    """The map with the names of the ABI in its words (the Lean terms as they are), and `fields` with them."""
    storage, msgs = abi_renames(abi)

    def put(x, sub):
        def f(t):
            for a, b in sub:
                t = t.replace(a, b)
            return t
        return words(x, f)

    base = [("data.field%d" % i, "data.%s" % n) for i, n in reversed(list(enumerate(storage)))]
    base += [(op, "%s (%s)" % (name, op)) for op, (name, _) in msgs.items() if op]
    for m in j["maps"]:
        for l in m["loops"]:
            l["paths"] = [put(p, base) for p in l["paths"]]
        ps = []
        for p in m["paths"]:
            ops = [op for op in msgs if op and any(t["class"] == "op" and t["eq"] and op in t["text"] for t in conds(p))]
            sub = [(a, b) for op in ops for a, b in msgs[op][1].items()]
            ps.append(put(p, base + sub))
        m["paths"] = ps
    return j, {put(k, base): v for k, v in fields.items()}

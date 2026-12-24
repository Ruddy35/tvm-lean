"""The first screen of the page: who can change what, who can take money out, who can change the code, what happens with a
wrong message, in plain words, for a reader who is no programmer. A reading of the map (report.py), no proof."""
from __future__ import annotations

import words as w
from words import T, about, expr, num, tag, walk

VALUE, BALANCE = ["v", "val"], ["v", "bal"]


# ---- who ---------------------------------------------------------------------------------------------

# who sends a message of a standard (by its op): what the standard calls them
SENDERS = {
    0x0f8a7ea5: ("the owner of the jettons", "владелец жетонов"), 0x595f07bc: ("the owner of the jettons", "владелец жетонов"),
    0x178d4519: ("the jetton's minter", "главный контракт жетона"), 0x7bdd97de: ("a wallet of this jetton", "кошелёк этого жетона"),
    0x5fcc3d14: ("the owner of the NFT", "владелец NFT"), 0x6578746e: ("an extension", "расширение"), 0x706c7567: ("a plugin", "плагин"),
}


def roles_by_field(R, maps):
    """What the standards call the address stored in a field of the data: by the ops its holder may send."""
    out = {}
    for k, m in maps.items():
        for p in m["paths"]:
            if p["kind"] == "fail" or p.get("op") not in SENDERS:
                continue
            for r in R.rights(p):
                if r[0] == "sender" and tag(r[1]) == "f" and str(r[1][1]).startswith("data"):
                    out.setdefault(w.key(r[1][:3]), T(*SENDERS[p["op"]]))
    return out


def person(R, r, op, fields):
    """Whoever the condition `r` of a path (`report.rights`) lets through, in plain words; `None`: no restriction."""
    kind, x = r
    if kind == "or":
        ps = [person(R, y, op, fields) for y in x]
        return None if None in ps else T(" or ", " или ").join(ps)
    if not R.restricts(r):
        return None
    stored = tag(x) == "f" and str(x[1]).startswith("data")
    if kind == "member":
        name = T(*SENDERS[op]) if op in SENDERS else None
        return T("an address in its list `%s`", "адрес из его списка `%s`") % expr(x) + (T(" (by the standard, %s)", " (по стандарту это %s)") % name if name else "")
    if kind == "sig":
        return T("whoever holds the secret key of `%s`", "владелец секретного ключа к `%s`") % expr(x) if stored else \
            T("whoever holds the secret key of `%s`", "владелец секретного ключа к `%s`") % R.short(expr(x), 60)
    if stored:
        name = fields.get(w.key(x[:3]))
        return T("the address in `%s`", "адрес из `%s`") % expr(x) + (T(" (by the standard, %s)", " (по стандарту это %s)") % name if name else "")
    if about(x, lambda y: y[0:1] == ["hash"]):
        name = T(*SENDERS[op]) if op in SENDERS else None
        # (the ops of the minter come from the other wallets too: these have a computed address)
        if op == 0x178d4519:
            name = T("another wallet of the same jetton", "другой кошелёк того же жетона")
        return T("a contract whose address it computes from that contract's code and data", "контракт, чей адрес он сам вычисляет по коду и данным того контракта") + (
            T(" (by the standard, %s)", " (по стандарту это %s)") % name if name else "")
    return T("the address `%s`", "адрес `%s`") % R.short(expr(x), 80)


def people(R, p, fields):
    ps = [person(R, r, p.get("op"), fields) for r in R.rights(p)]
    ps = list(dict.fromkeys(x for x in ps if x))
    if ps:
        return T(" and ", " и ").join(ps)
    if R.bounced(p):
        return T("the network, when a message this contract sent comes back", "сеть, когда возвращается сообщение, отправленное самим контрактом")
    return T("**anyone**", "**кто угодно**")


# ---- what ----------------------------------------------------------------------------------------------

def is_part(v, t):
    """Whether the amount `v` is a summand of `t`."""
    return t == v or tag(t) == "+" and any(is_part(v, x) for x in t[1:])


def not_negative(t):
    """Whether the number `t` is at least 0 whatever its variables are: made without a subtraction."""
    n = num(t)
    return n >= 0 if n is not None else not any(x[0:1] == ["-"] for x in walk(t))


def money(R, p, a):
    """What a message sent takes with it: `(class, words)`. Classes: `none`, `in` (no more than came with the message), `out`."""
    n = num(a["mode"])
    if n is None:
        return "out", T("as much as the request says (the mode of sending is its choice)", "сколько скажет запрос (режим отправки выбирает он)")
    msg = R.parse_message(a["message"])
    if n & 128:
        return "out", T("**the whole balance**", "**весь баланс**")
    if msg is None:
        return "out", T("any message it is asked to send, with any amount", "любое сообщение, которое его просят отправить, с любой суммой") if about(a["message"], R.from_request) else \
            T("the message `%s`, whatever it carries", "сообщение `%s` с тем, что в нём есть") % R.short(expr(a["message"]), 60)
    if msg.get("external"):
        return "none", ""
    v = msg["value"]
    if n & 64:
        if num(v) == 0:
            return "in", ""
        return "out", T("the money of the message plus `%s`", "деньги сообщения и ещё `%s`") % R.short(expr(v), 60)
    if num(v) == 0:
        return "none", ""
    if num(v) is not None:
        return "out", w.amount_text(num(v)) if w.is_money(v) else "`%s`" % expr(v)
    # less than the value of the message: the value less something, or an amount a condition compares with it
    base, less = v, []
    while tag(base) == "-":
        base, less = base[1], less + [base[2]]
    if less and base == VALUE:
        if all(not_negative(x) for x in less):
            return "in", ""
        return "out", T("the money of the message but for a part it keeps (`%s`)", "деньги сообщения, кроме части, которую он оставляет себе (`%s`)") % R.short(expr(v), 120)
    for t in R.conds(p):
        c = t["c"]
        if c[0] in ("<", "≤") and c[2] == VALUE and is_part(v, c[1]):
            return "in", ""
    if less and base == BALANCE:
        return "out", T("the balance but for a part it keeps (`%s`)", "баланс, кроме части, которую он оставляет себе (`%s`)") % R.short(expr(v), 80)
    if R.from_request(v):
        return "out", T("the amount the message names (`%s`)", "сумму, которую называет сообщение (`%s`)") % expr(v)
    return "out", "`%s`" % R.short(expr(v), 80)


def change_kind(ch):
    """How a path changes a field, in a word: `(word, field)`."""
    nm, _, t, old = ch
    if old is not None and tag(t) in ("+", "-"):
        a, b = t[1], t[2]
        from_old = lambda x: tag(x) == "f" and tag(old) == "f" and x[1:3] == old[1:3]
        if tag(t) == "+" and (from_old(a) or from_old(b)):
            n = num(b if from_old(a) else a)
            return (T("increase", "увеличить") if n is None else T("increase by %d", "увеличить на %d") % n), nm
        if tag(t) == "-" and from_old(a):
            return T("decrease", "уменьшить"), nm
    return T("replace", "заменить"), nm


# ---- the screen ----------------------------------------------------------------------------------------

def field_words(nm, seen):
    """A field of the data, with what it is the first time it is named."""
    if nm in seen:
        return "`%s`" % nm
    seen.add(nm)
    for c, o, kind, ln in w.NAMES.data:
        if c == "data" and w.NAMES.field(c, o) == nm:
            return "`%s` (%s)" % (nm, w.kind_words(kind, ln))
    return "`%s`" % nm


def refuses(R, m):
    """Whether some message of the kind is refused for what it says (not only for cells too short, or a `c7` the network
    never gives)."""
    for p in R.all_paths(m):
        if p["kind"] == "fail" and any(t["cls"] in ("op", "sender", "signature", "body", "data", "value", "end", "size") for t in R.conds(p)):
            return True
    return False


def listed(xs):
    return ", ".join(xs[:-1]) + T(" and ", " и ") + xs[-1] if len(xs) > 1 else "".join(xs)


def answers(R, maps, flags):
    """`R`: the module report.py; `maps`: the maps by kind; `flags`: how many places it marks."""
    fields = roles_by_field(R, maps)
    changes, sends, codes, plain, unknown = {}, {}, {}, [], 0
    paid, touched = False, set()
    for k, m in maps.items():
        for p0 in m["paths"]:
            if p0["kind"] == "fail":
                continue
            with R.In(p0):
                for p, rounds in R.ends_through(m, p0):
                    if p["kind"] == "unmapped":
                        unknown += 1
                        continue
                    if k.startswith("ext") and not R.accepts(p, rounds):
                        continue
                    who = people(R, p, fields)
                    ch = R.data_changes(p)
                    did = False
                    for c in ch or []:
                        kind, nm = change_kind(c)
                        l = changes.setdefault(who, {}).setdefault(kind, [])
                        touched.add(nm)
                        did = True
                        if nm not in l:
                            l.append(nm)
                    for a in [x for x in p["outcome"].get("actions", [])] + [x for _, r in rounds for x in R.round_actions(r)]:
                        if a["kind"] == "send":
                            cls, text = money(R, p, a)
                            l = sends.setdefault(who, {"in": 0, "out": []})
                            did = True
                            if cls == "in":
                                l["in"] += 1
                            elif cls == "out" and text not in l["out"]:
                                l["out"].append(text)
                        elif a["kind"] in ("setcode", "setlibcode", "changelib"):
                            codes.setdefault(who, 0)
                            did = True
                        elif R.whole_list(a):
                            did = True
                            t = T("anything: the list of actions is taken from the request as it is", "что угодно: список действий берётся из запроса как есть")
                            l = sends.setdefault(who, {"in": 0, "out": []})
                            if t not in l["out"]:
                                l["out"].append(t)
                            codes.setdefault(who, 0)
                    if not did and k.startswith("int"):
                        plain.append(p)
        if k.startswith("ext"):
            paid = paid or bool(R.fails(m)[1])
    out = ["## " + T("The answers", "Главное"), ""]
    if unknown:
        out += [T("⚠ **The map has %d places that were not followed**: the answers below do not cover them.",
                  "⚠ **В карте %d неразобранных мест**: ответы ниже их не учитывают.") % unknown, ""]
    # what can be changed, by whom
    out += ["**%s**" % T("Who can change what it stores?", "Кто может менять то, что он хранит?"), ""]
    seen = set()
    for who, d in changes.items():
        out.append("- %s: %s." % (R.cap(who), listed([kind + " " + ", ".join(field_words(n, seen) for n in ns) for kind, ns in d.items()])))
    if not changes:
        out.append("- " + T("Nobody: no message changes its data.", "Никто: ни одно сообщение не меняет его данных."))
    elif not unknown and T("**anyone**", "**кто угодно**") not in changes:
        out.append("- " + T("Nobody else, and in no other way.", "Больше никто и никак иначе."))
    fixed = [w.NAMES.field(c, o) for c, o, _, _ in w.NAMES.data if c == "data" and w.NAMES.field(c, o) not in touched]
    if fixed and changes and "data" not in touched and not unknown:
        out.append("- " + T("Nobody can ever change: %s.", "Не может изменить никто и никогда: %s.") % ", ".join(field_words(x, seen) for x in fixed))
    # money
    out += ["", "**%s**" % T("Who can take money out of it?", "Кто может забрать с него деньги?"), ""]
    takers = {who: d for who, d in sends.items() if d["out"]}
    movers = [who for who, d in sends.items() if not d["out"] and d["in"]]
    for who, d in takers.items():
        # (amounts that differ in the formula only: one of them)
        by = {}
        for t in d["out"]:
            by.setdefault(t.split(" (`")[0], []).append(t)
        ts = [min(l, key=len).replace(" (`", T(" (as `", " (например, `") if len(l) > 1 else " (`") for l in by.values()]
        out.append("- %s — %s." % (R.cap(who), "; ".join(ts[:4]) + (T("; and other amounts", "; и другие суммы") if len(ts) > 4 else "")))
    if not takers:
        out.append("- " + (T("Nobody.", "Никто.") if not unknown else T("Nobody on the paths followed.", "На разобранных путях никто.")) + (
            T(" It only passes on the money that comes with a message.", " Он только передаёт дальше деньги, пришедшие с самим сообщением.") if movers else ""))
    elif movers:
        out.append("- " + T("No more than they sent with the message itself: %s.", "Не больше, чем прислали с самим сообщением: %s.") % "; ".join(movers))
    if any(not R.bounced(p) for p in plain):
        out.append("- " + T("Money sent with no request stays on its account.", "Деньги, присланные просто так, остаются на его счёте."))
    # the code
    out += ["", "**%s**" % T("Can its code be replaced?", "Можно ли подменить его код?"), ""]
    if codes:
        out.append("- " + T("Yes: %s.", "Да: %s.") % "; ".join(codes))
    else:
        out.append("- " + (T("No: no message changes it.", "Нет: ни одно сообщение его не меняет.") if not unknown else
                           T("Not on the paths followed.", "На разобранных путях — нет.")))
    # a wrong message
    out += ["", "**%s**" % T("What happens with a wrong message?", "Что будет с неправильным сообщением?"), ""]
    ints = [m for k, m in maps.items() if k.startswith("int")]
    if ints and not any(refuses(R, m) for m in ints):
        out.append("- " + T("From another contract or wallet: none is wrong for it, it takes every one, and the money stays on its account.",
                            "От другого контракта или кошелька: неправильных для него нет, он принимает любое, и деньги остаются на его счёте."))
    elif ints:
        out.append("- " + T("From another contract or wallet: it is refused, nothing here changes. The network sends its money back, less the fees, if the message asked "
                            "for that (`bounce`, as wallets do by default); otherwise the money stays on this account.",
                            "От другого контракта или кошелька: отклоняется, здесь ничего не меняется. Деньги сеть вернёт отправителю за вычетом комиссий, если "
                            "сообщение об этом просило (`bounce`: кошельки так делают по умолчанию); иначе они останутся на этом счёте."))
        why = reasons(R, maps)
        if why:
            out.append("- " + T("Reasons it gives: %s.", "Причины, которые он называет: %s.") % "; ".join(why))
    if any(k.startswith("ext") for k in maps):
        takes = any(p["kind"] not in ("fail",) for k, m in maps.items() if k.startswith("ext") for p in m["paths"])
        out.append("- " + (T("From outside the network: none is taken.", "Снаружи сети: он не принимает никаких.") if not takes else
                           T("From outside the network (as a wallet's application sends): dropped at no cost.", "Снаружи сети (как от приложения кошелька): отбрасывается, это ничего не стоит.") if not paid else
                           T("From outside the network: dropped at no cost; but some, once let in, can still fail: then this contract pays the fee and nothing is done.",
                             "Снаружи сети: отбрасывается, это ничего не стоит; но некоторые, уже принятые, могут сорваться: тогда комиссию платит этот контракт, а дело не сделано.")))
    if flags:
        out += ["", T("**Look at** the marks in \"What to look at\" below: %d.", "**Обратите внимание** на метки в разделе «На что обратить внимание» ниже: %d.") % flags]
    return out + [""]


def reasons(R, maps):
    """The exit codes of the refusals that say something to a person, with the words for them."""
    out = []
    for k, m in maps.items():
        if not k.startswith("int"):
            continue
        for code in R.fails(m)[0]:
            if code.isdigit() and int(code) in w.EXIT_HINTS:
                s = T(*w.EXIT_HINTS[int(code)])
                s = s.split(": ", 1)[-1] + " (%s)" % code
                if s not in out:
                    out.append(s)
    return out[:6]

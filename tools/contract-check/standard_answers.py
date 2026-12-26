"""The first screen of the page of `contract-check --standard` (standard_page.py), for a person who does not program: can a
stranger take its TON, make it order other contracts about (move its tokens, mint, pay out), change the owner or the key, replace the
code, use a signed message twice, burn its TON on the fees of external messages.

A question asks what the theorem behind the answer `proved` says, no more: a reader takes the sentence at its word. What lies next to
it and is not shown (tokens, balances in the data, fees of internal messages) is said beside the answer.

Each answer is one of three:

* `proved`: no, and the rules named say so, theorems of the module checked by the kernel, over every kind of transaction;
* `open`: not proved, with the paths of the code on which the tool does not see what would forbid it;
* `unseen`: not looked at, or not to the end: nothing follows, neither good nor bad.

A stranger is whoever the data does not name: a rule `only a message of X` answers nothing if a stranger can make himself X.
So an answer that rests on a key or an address of the data is `proved` only if what is written there is itself shown to
change by such messages only (`Part.safe`)."""

from __future__ import annotations

import json

import standard_orders as O
from words import T

# those who are nobody in particular: what they may do is open to everybody
OPEN = ("op", "bounced", "anybody", "anyExternal", "anyInternal")
TOPICS = ("ton", "orders", "owner", "code", "replay", "gas")


def norm(x):
    return json.loads(json.dumps(x))


def title(topic: str) -> str:
    return {"ton": T("Can a stranger take its TON?", "Может ли посторонний забрать его тонкоины (TON)?"),
            "orders": T("Can a stranger make it order other contracts about (move its tokens, mint, pay out)?",
                        "Может ли посторонний заставить его распоряжаться через другие контракты: двигать жетоны, выпускать, выплачивать?"),
            "owner": T("Can a stranger change the owner or the key?", "Может ли посторонний сменить владельца или ключ?"),
            "code": T("Can a stranger replace the code?", "Может ли посторонний подменить код?"),
            "replay": T("Can a signed message be used twice?", "Может ли подписанное сообщение сработать дважды?"),
            "gas": T("Can a stranger burn its TON on fees with external messages?", "Может ли посторонний сжечь его тонкоины на комиссиях внешними сообщениями?")}[topic]


def label(verdict: str, topic: str = "") -> str:
    if (verdict, topic) == ("open", "orders"):
        return T("Not proved: here is what a stranger can make it send", "Не доказано: вот что посторонний может заставить его отправить")
    return {"proved": T("No: proved", "Нет: доказано"),
            "open": T("Not proved: here is the path", "Не доказано: вот путь"),
            "unseen": T("Not looked at", "Не проверено")}[verdict]


class Part:
    """What one proof shows (`parts` of the result), as the answers need it."""

    def __init__(self, r: dict, part: dict):
        self.r, self.part = r, part
        self.rules = {x["topic"]: x for x in part["rules"] if x["topic"] != "field"} if part else {}
        self.fields = {x["field"]: x for x in part["rules"] if x["topic"] == "field"} if part else {}
        self.places = [norm(f["place"]) for f in r["fields"]]

    def shown(self, topic: str) -> bool:
        return self.part.get("proved", False) and self.rules.get(topic, {}).get("status") == "shown"

    def rule_of(self, place) -> dict | None:
        """The rule that says who changes the field at the place."""
        i = self.places.index(norm(place)) if norm(place) in self.places else None
        if self.fields.get(i, {}).get("status") == "shown":
            return self.fields[i]
        if self.shown("data"):
            return self.rules["data"]
        return self.fields.get(i)

    def unsafe(self, who: list, seen: tuple = ()) -> list:
        """The places the authority `who` rests on that are not shown to change by it alone: `[(place, rule or None)]`."""
        out = []
        for kind, x in who:
            if kind in OPEN:
                # everybody may, by this: said of what is asked itself; of a field it rests on, that others can change it (below)
                if not seen:
                    out.append((kind, x))
                continue
            if kind == "clock":
                continue
            if kind == "self":
                # its own messages say what those say who make it send
                send = self.rules.get("send")
                if send is None or send["status"] != "shown":
                    out.append((None, send))
                elif "self" not in seen:
                    out += self.unsafe(send["who"], tuple(x for x in seen if x != "self") + ("self",)) if seen else [
                        (k, x) for k, x in send["who"] if k in OPEN] + self.unsafe([w for w in send["who"] if w[0] != "self"], ("self",))
                continue
            if kind == "senderIn":
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "refs" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "refs"))
                continue
            if kind in ("sibling", "siblingIn"):
                # (whoever deploys one is it: the parts of its data that are free are his to choose)
                _, parts, refs = x[1] if kind == "siblingIn" else x
                if any(p[0] in ("addr", "any") for p in parts) or None in refs:
                    out.append(("sibling", None))
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or kind == "siblingIn" and any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "sibling" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "sibling"))
                continue
            place = norm(x[0] if kind in ("signer", "listed") else x)
            if kind == "listed":
                # the list itself is a reference of the data
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown":
                    out.append((None, rest))
                elif "refs" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "refs"))
            if str(place) in seen:
                continue
            rule = self.rule_of(place)
            if rule is None or rule["status"] != "shown" or any(k in OPEN for k, _ in rule["who"]):
                out.append((place, rule))
            else:
                out += self.unsafe(rule["who"], (*seen, str(place)))
        return out


class Answers:
    """`orders`: the messages the path of an id sends, as standard_orders.py says them; `op_of`: the operation of the message that sets the path off."""

    def __init__(self, r: dict, field_of, who_words, kind_words, orders, op_of):
        self.r, self.field_of, self.who_words, self.kind_words, self.orders_of, self.op_of = r, field_of, who_words, kind_words, orders, op_of
        self.paths = {p["id"]: p for p in r["paths"]}
        full = next((p for p in r["parts"] if p["scope"] == "all" and p["proved"]), None)
        self.full = Part(r, full) if full else None
        self.large = bool(r["probe"].get("large"))
        self.halves = [p for p in r["parts"] if p["scope"] != "all" and p["proved"]]

    # each question: (verdict, sentences, paths, rules it rests on)

    def of(self, topic: str) -> dict:
        if topic == "gas":
            verdict, text, paths, names = self.gas()
        elif not self.full:
            verdict, text, paths, names = self.halved(topic)
        else:
            verdict, text, paths, names = getattr(self, topic)(self.full)
        return {"topic": topic, "verdict": verdict, "text": text, "paths": paths, "rules": names, "remark": self.remark(topic, verdict, paths)}

    def remark(self, topic: str, verdict: str, paths: list[str]) -> str:
        """A few words beside the verdict in the table, where the verdict alone could be taken for more."""
        if topic == "orders" and verdict == "open":
            ops = list(dict.fromkeys(o["op"] for i in paths for o in self.orders_of(i)))
            names = [f"`{O.short(o)}`" + (f" ({O.moves(o)})" if o in O.MOVES else "") for o in sorted(
                (o for o in ops if isinstance(o, int)), key=lambda o: (o not in O.MOVES, o in O.TELLS))]
            names += [T("plain payments", "простые переводы")] * (None in ops)
            if any(isinstance(o, str) for o in ops) or any(not self.orders_of(i) for i in paths):
                names.append(T("other messages", "другие сообщения") if names else T("what, the tool did not see", "что именно, инструмент не увидел"))
            return ", ".join(names[:4] + ([T("more below", "ещё ниже")] if len(names) > 4 else []))
        if topic == "owner" and self.full and verdict == "proved":
            return T("but a stranger can change other data", "но другие данные посторонний изменить может") if self.moved(self.full)[0] else ""
        return ""

    def all(self) -> list[dict]:
        return [self.of(t) for t in TOPICS]

    def halved(self, topic: str):
        """Without a proof over all kinds of transaction: what is known of one kind, and that the rest was not looked at."""
        rules = {"ton": ("send", "to"), "orders": ("send", "to"), "owner": ("data",), "code": ("code",), "replay": ("replay",)}[topic]
        text, names = [], []
        for half in self.halves:
            p = Part(self.r, half)
            what = {"ext": T("Of external messages only", "Только о внешних сообщениях"),
                    "int": T("Of internal messages only", "Только о внутренних сообщениях")}[half["scope"]]
            for t in rules:
                if p.shown(t):
                    names.append(p.rules[t]["name"])
                    who = p.rules[t]["who"]
                    text.append(what + T(" it is proved: ", " доказано: ") + {
                        "send": T("the contract sends only when told by ", "контракт отправляет что-либо, только если это ") + self.who_words(self.r, who)
                        if who else T("the contract sends nothing", "контракт ничего не отправляет"),
                        "to": T("what it sends goes to addresses of its data", "то, что он отправляет, идёт на адреса из его данных"),
                        "data": T("the data changes only by ", "данные меняет только ") + self.who_words(self.r, who)
                        if who else T("they do not change the data", "данных они не меняют"),
                        "code": T("the code changes only by ", "код меняет только ") + self.who_words(self.r, who)
                        if who else T("they do not change the code", "кода они не меняют"),
                        "replay": T("each needs the counter of the data, which then grows", "каждому нужен счётчик из данных, и он после этого растёт")}[t] + ".")
            if topic == "code" and half["codeFixed"]:
                text.append(what + T(" it is proved: they do not change the code.", " доказано: кода они не меняют."))
        text.append(T("The tool did not follow every path of the code, so of the contract as a whole it says nothing here.",
                      "Инструмент прошёл не все пути кода, поэтому о контракте целиком здесь ничего не сказано."))
        return "unseen", text, [], names

    def keeps(self, q: dict, place) -> bool:
        """Whether a path followed step by step puts the field at the place back (all of the data: no place)."""
        return q.get("dataKept", True) or place is not None and norm(place) in [norm(self.place(x)) for x in q.get("kept", [])]

    def passed_on(self, who: list, what: tuple, place=None) -> list[str]:
        """The paths on which one of `who` that the data name by an address does it at the word of others: a token wallet that tells of tokens that came.
        `place`: the field of the data asked about."""
        named = [norm(x) for x in who if x[0] in ("sender", "senderIn")]
        does = lambda q: {"send": not q["quiet"], "data": not self.keeps(q, place), "code": not q.get("codeKept", True),
                          "more": not q["quiet"] and not (q.get("within") and q.get("once"))}
        return [q["id"] for q in self.r["paths"] if (
            q.get("via") in named and set(q["what"]) & set(what) if self.large else
            q["kind"] == "internal" and self.op_of(q["id"]) in O.PASSED_ON and any(does(q)[k] for k in what) and any(["sender", norm(self.place(s))] in named for s in q.get("from", [])))]

    @staticmethod
    def place(x):
        return [x["after"], x["part"]] if isinstance(x, dict) else x

    def weak(self, part: Part, who: list, what: tuple = ("data", "send", "code", "more"), place=None) -> tuple[list[str], list[str]]:
        """Why the authority `who` is not enough: the sentences and the paths."""
        text, paths = [], self.passed_on(who, what, place)
        if paths:
            text.append(T("But one of these writes to it at the word of others: whoever sends the contract tokens (or an NFT) makes its token wallet tell it so.",
                          "Но кто-то из них пишет ему по чужой воле: кто пришлёт контракту жетоны (или NFT), тот заставит кошелёк жетонов сообщить ему об этом."))
        for place, rule in part.unsafe(who):
            if place in OPEN:
                paths += [q["id"] for q in self.r["paths"] if (q.get("op") == rule if place == "op" else q["id"] == "bounced" if place == "bounced" else
                                                               q["id"].startswith("any-")) and set(q.get("what", [])) & set(what)]
                text.append(T("But for the operations below the tool saw nobody asked for whom the data name: take them as open to everybody until their code is read.",
                              "Но для операций ниже инструмент не увидел проверки, что пишет кто-то из названных в данных: считайте их открытыми для всех, пока не прочитан их код.") if place != "bounced" else
                            T("But also a message of its own that came back does it: what is in one was not looked at.",
                              "Но это же делает и вернувшееся сообщение самого контракта: что в нём, не проверено."))
                continue
            if place == "sibling":
                text.append(T("But anyone can deploy such a contract, with data of his own choice where it is free: what it then asks for is up to its code, which was not looked at here.",
                              "Но развернуть такой контракт, со своими данными там, где они свободны, может кто угодно: о чём он потом попросит, зависит от его кода, а здесь тот не проверялся."))
                paths += [q["id"] for q in self.r["paths"] if (q.get("sibling") and set(q.get("what", [])) & set(what) if self.large else
                                                               q.get("siblings") and not q.get("from") and not q["quiet"] and "send" in what)]
                continue
            f = self.field_of(self.r, place) if place is not None else T("the references of the data", "ссылки данных")
            text.append(T(f"But it is not shown who can change {f}: whoever can, can become the one who is asked.",
                          f"Но кто может изменить {f}, не показано: кто может, тот может сам стать тем, кого спрашивают."))
            paths += rule["paths"] if rule else []
        return list(dict.fromkeys(text)), list(dict.fromkeys(paths))

    def who_only(self, part: Part, who: list, good: str, names: list[str], what: tuple = ("send",)):
        text, paths = self.weak(part, who, what)
        return ("open" if text else "proved"), [good, *text], paths, names

    FEES = ("The fees of what it sends may come out of its own TON: that was not looked at.",
            "Комиссии за то, что он отправляет, могут идти из его собственных тонкоинов: это не проверено.")

    def ton(self, p: Part):
        """The TON its messages carry (`Tx.SendsBy`; `SendsTo`; `SendsBack`, `SendsWithin`, `SendsOnce`): not tokens, not fees."""
        rules = p.rules
        send = rules.get("send")
        few = p.shown("within") and p.shown("once")
        if p.shown("send") and not (self.large and few and send["who"]):
            if not send["who"]:
                return "proved", [T("The contract never sends anything, to anybody.", "Контракт никому ничего не отправляет.")], [], [send["name"]]
            m = self.who_words(self.r, send["who"])
            return self.who_only(p, send["who"], T(f"Only {m} makes the contract send anything.", f"Отправить что-либо контракт заставляет только {m}."), [send["name"]])
        if p.shown("to"):
            to = rules["to"]
            who = [("sender", s) for s in to["places"]]
            f = ", ".join(self.field_of(self.r, s) for s in to["places"])
            good = T(f"Anyone may set off a payment, but all of it goes to the address in {f}.", f"Вызвать отправку может любой, но всё идёт на адрес из {f}.")
            theirs = send["paths"] if send else []
            if all(O.harmless(o["op"]) for i in theirs for o in self.orders_of(i)):
                return self.who_only(p, who, good, [to["name"]])
            if not few:
                return "open", [good, T("That is proved. But the message there is an order, and what comes of the TON in it is not: a token wallet gives what is left to whomever the order names.",
                                        "Это доказано. Но сообщение туда — приказ, и что станет с тонкоинами в нём, не доказано: кошелёк жетонов отдаёт остаток тому, кого приказ назовёт.")
                                ], theirs, [to["name"]]
        if all(p.shown(t) for t in ("back", "within", "once")):
            who = [x for t in ("back", "within", "once") for x in rules[t]["who"]]
            m = T(" (but for ", " (кроме такого: ") + self.who_words(self.r, who) + ")" if who else ""
            return self.who_only(p, who, T(f"Whoever writes to it{m} gets at most one message back, with no more TON than came with theirs. ",
                                          f"Кто ему пишет{m}, получает в ответ не больше одного сообщения и не больше тонкоинов, чем пришло с его собственным. ") + T(*self.FEES),
                                 [rules[t]["name"] for t in ("back", "within", "once")])
        if few:
            who = rules["within"]["who"] + [x for x in rules["once"]["who"] if x not in rules["within"]["who"]]
            m = T(" (but for ", " (кроме такого: ") + self.who_words(self.r, who) + ")" if who else ""
            v, text, paths, names = self.who_only(p, who, T(f"Whoever writes to it{m} makes it send one message at most, with no more TON than came with theirs.",
                                                            f"Кто ему пишет{m}, может вызвать не больше одного сообщения, и тонкоинов в нём не больше, чем пришло с его собственным."),
                                                  [rules[t]["name"] for t in ("within", "once")], ("more",))
            return v, [*text, T("What that message orders is the next question. ", "Что это сообщение велит, — следующий вопрос. ") + T(*self.FEES)], paths, names
        bad = [q for t in ("back", "within", "once") if t in rules for q in rules[t]["paths"]] or (send["paths"] if send else [])
        text = [T("On these paths the contract sends a message, and the tool does not see that only someone named in its data can ask for it, "
                  "nor that it only returns what came.",
                  "На этих путях контракт отправляет сообщение, и инструмент не видит, что попросить об этом может только тот, кто назван в "
                  "данных, или что он лишь возвращает пришедшее.")]
        if all(p.shown(t) for t in ("back", "within")):
            text = [T("Each message goes back to whoever wrote, with no more TON than they sent, but there may be more than one: the sum is not proved.",
                      "Каждое сообщение идёт обратно написавшему и несёт не больше тонкоинов, чем он прислал, но их может быть несколько: сумма не доказана.")]
        return "open", text, list(dict.fromkeys(bad)), []

    MEANT = ("Whether that is meant (an exchange must pay out) or a hole depends on whether the contract has checked who told it, and what: look at the condition there.",
             "Задумано ли это (биржа обязана выплачивать) или это дыра, зависит от того, проверил ли контракт, кто ему это велел и что: посмотрите там на условие.")

    def orders(self, p: Part):
        """What it sends at the word of others, whatever TON that carries (`Tx.SendsBy`; `Tx.SendsBack` with what the answers say as the tool saw it):
        the tokens of a contract are moved by messages with hardly any TON."""
        send, back = p.rules.get("send"), p.rules.get("back")
        if p.shown("send"):
            if not send["who"]:
                return "proved", [T("The contract never sends anything, to anybody.", "Контракт никому ничего не отправляет.")], [], [send["name"]]
            m = self.who_words(self.r, send["who"])
            good = T(f"Only {m} makes the contract send anything.", f"Отправить что-либо контракт заставляет только {m}.")
            text, paths = self.weak(p, send["who"], ("send",))
            if not text:
                return "proved", [good], [], [send["name"]]
            seen = [o for i in paths for o in self.orders_of(i)]
            if self.large and seen and all(o["to"] == "sender" for o in seen) and all(k in OPEN for k, _ in p.unsafe(send["who"])):
                text.append(T("As far as the tool saw, all of it goes back to whoever wrote; that is not proved.",
                              "Насколько инструмент видел, всё это идёт обратно написавшему; это не доказано."))
            return "open", [good, *text, T(*self.MEANT)], paths, [send["name"]]
        theirs = send["paths"] if send else []
        seen = [o for i in theirs for o in self.orders_of(i)]
        if p.shown("to"):
            f = ", ".join(self.field_of(self.r, s) for s in p.rules["to"]["places"])
            return "open", [T(f"Anyone may make the contract send these messages; all of them go to the address in {f}, that is proved.",
                              f"Заставить контракт отправить эти сообщения может кто угодно; все они идут на адрес из {f}, это доказано."), T(*self.MEANT)], theirs, [p.rules["to"]["name"]]
        if p.shown("back"):
            m = T("But for ", "На любое сообщение, кроме такого: ") + self.who_words(self.r, back["who"]) if back["who"] else ""
            good = T(f"{m}, whatever the contract sends goes back to whoever wrote, to no other contract." if m else "Whatever the contract sends goes back to whoever wrote, to no other contract.",
                     f"{m}, — контракт отвечает только написавшему, и никакому другому контракту ничего не шлёт." if m else "Контракт отвечает только написавшему, и никакому другому контракту ничего не шлёт.")
            weak, paths = self.weak(p, back["who"], ("send",)) if back["who"] else ([], [])
            if weak:
                return "open", [good, *weak, T(*self.MEANT)], paths, [back["name"]]
            # one who writes may be a contract that a stranger has made write: a token wallet that tells of tokens that came. It gets the answer, and could obey it.
            if not seen or not all(O.harmless(o["op"]) for o in seen):
                return ("open", [good, T("That is proved. But a stranger can write through another contract, as a token wallet that tells of tokens that came; that one gets the answer, "
                                         "and may obey it:",
                                         "Это доказано. Но посторонний может написать и через другой контракт, например через кошелёк жетонов, который сообщает о пришедших жетонах; ответ получит "
                                         "тот, и может его послушаться:")], theirs, [back["name"]])
            says = "; ".join(dict.fromkeys(o["words"][O.lang()] for o in seen))
            return "proved", [good, T(f"What it answers, as the tool read it off the code: {says}. That is no order by any standard it knows.",
                                      f"Что он отвечает, как инструмент прочёл по коду: {says}. По известным ему стандартам это не приказ.")], [], [back["name"]]
        return ("open", [T("On these paths the contract sends a message, and the tool does not see that only someone named in its data can ask for it.",
                           "На этих путях контракт отправляет сообщение, и инструмент не видит, что попросить об этом может только тот, кто назван в данных."), T(*self.MEANT)],
                theirs, [])

    def moved(self, p: Part) -> tuple[list[str], list[str]]:
        """What of the data a stranger can change as far as the tool sees, but for the owner and the keys: the fields in words, and the paths."""
        data = p.rules.get("data")
        if p.shown("data"):
            bad = [(k, x) for k, x in p.unsafe(data["who"]) if k in OPEN or k == "sibling"]
            if not bad and not self.passed_on(data["who"], ("data",)):
                return [], []
            _, paths = self.weak(p, data["who"], ("data",))
            seen = [q for q in self.r["paths"] if q["id"] in paths]
            if not self.large:
                out = [f"`field{i}` ({self.kind_words(f['kind'], f['place'][1])})" for i, f in enumerate(self.r["fields"]) if any(not self.keeps(q, f["place"]) for q in seen)]
                return out + [T("the rest of the data", "остальные данные")] * any(not q.get("dataKept") and not q.get("restKept") for q in seen), paths
            names = [tuple(x) for q in seen for x in q.get("sets") or []]
            blind = not seen or any(not q.get("sets") for q in seen)
            return list(dict.fromkeys(x[O.lang()] for x in names)) + ([T("data whose place the tool did not see", "данные, места которых инструмент не увидел")] if blind else []), paths
        out, paths = [], []
        for i, f in enumerate(self.r["fields"]):
            rule = p.fields.get(i)
            if rule and rule["status"] == "shown" and not any(k in OPEN for k, _ in rule["who"]) and not self.passed_on(rule["who"], ("data",), f["place"]):
                continue
            if norm(f["place"]) not in sum(self.asked(p), []):  # (of those the answer says it by itself)
                out.append(f"`field{i}` ({self.kind_words(f['kind'], f['place'][1])})")
            paths += (rule or data or {"paths": []})["paths"]
        rest = p.rules.get("rest")
        if rest and rest["status"] != "shown":
            out.append(T("the rest of the data", "остальные данные"))
            paths += rest["paths"]
        return out, list(dict.fromkeys(paths))

    def asked(self, p: Part) -> tuple[list, list]:
        """The places of the keys and addresses of the data the contract asks for, and of every other address it keeps."""
        asked = []
        for q in self.r["paths"]:
            asked += [norm(x) for x in q.get("from", [])] + [norm(s["key"]) for s in q.get("sigs", [])]
        asked = [self.place(x) for x in asked]
        for x in p.part["rules"]:
            for kind, y in x["who"]:
                if kind in ("signer", "listed", "sender"):
                    asked.append(norm(y[0] if kind in ("signer", "listed") else y))
        asked = [x for i, x in enumerate(asked) if x in p.places and x not in asked[:i]]
        named = [f for f in p.places if f in asked]
        others = [norm(f["place"]) for f in self.r["fields"] if f["kind"] == "addr" and norm(f["place"]) not in asked]
        return named, others

    def owner(self, p: Part):
        """The keys and addresses the contract asks for, and every address it keeps; and what else of the data others can change: it may be
        worth as much (a balance, a price)."""
        if p.shown("data") and not p.rules["data"]["who"]:
            return "proved", [T("The data of the contract never changes.", "Данные контракта никогда не меняются.")], [], [p.rules["data"]["name"]]
        named, others = self.asked(p)
        moved, how = self.moved(p)
        if moved:
            rest = [T("**A stranger can change other data**: ", "**Другие данные посторонний изменить может**: ") + ", ".join(moved) + T(
                ". A balance, a reserve or a price kept there is worth money too: whether the contract changes it rightly was not looked at.",
                ". Баланс, резерв или цена, если они там лежат, — тоже деньги: верно ли контракт их меняет, не проверено.")]
        elif p.shown("data"):
            rest = [T("The rest of its data, too, changes only by those the data name.", "И остальные данные меняют только те, кто назван в данных.")]
        else:
            rest = []
        # the addresses in the references of the data: as good as the references
        inside = [w for x in p.part["rules"] for w in x["who"] if w[0] == "senderIn"]
        if inside and not named and not others:
            t, q = self.weak(p, inside[:1], ("data",))
            text = T("The addresses the contract asks for are in the references of its data.", "Адреса, о которых контракт спрашивает, лежат в ссылках его данных.")
            return ("open" if t else "proved"), [text, *t, *rest], list(dict.fromkeys([*q, *how])), [p.rules["data"]["name"]] if "data" in p.rules else []
        if not named and not others:
            return ("open" if moved else "unseen", [T("The tool found no key and no address in the data that the contract asks for.",
                                 "Инструмент не нашёл в данных ни ключа, ни адреса, о которых контракт спрашивает."), *rest], how, [])
        good, bad, paths, names = [], [], [], []
        for s in named + others:
            rule, f = p.rule_of(s), self.field_of(self.r, s)
            if rule is None or rule["status"] != "shown":
                bad.append(T(f"The tool does not see who may change {f}", f"Инструмент не видит, кто может изменить {f}") + (
                    "." if s in named else T(" (an address the contract keeps).", " (адрес, который контракт хранит).")))
                paths += rule["paths"] if rule else []
                continue
            names.append(rule["name"])
            if not rule["who"]:
                good.append(T(f"{f} never changes.", f"{f} никогда не меняется."))
                continue
            good.append(T(f"{f} changes only by {self.who_words(self.r, rule['who'])}.", f"{f} меняет только {self.who_words(self.r, rule['who'])}."))
            t, q = self.weak(p, rule["who"], ("data",), s)
            bad += t
            paths += q
        if inside:
            t, q = self.weak(p, inside, ("data",))
            bad += t
            paths += q
            good += [] if t else [T("It also asks for addresses in the references of its data: these change only by those the data name.",
                                    "Он спрашивает и об адресах в ссылках своих данных: их меняют только те, кто назван в данных.")]
        if p.shown("data") and not moved:
            names.append(p.rules["data"]["name"])
        if good and not bad:
            good.append(T("These are the addresses and keys of the data it compares those who write with.", "Это те адреса и ключи из данных, с которыми он сверяет, кто пишет.")
                        if not others else T("These are the addresses it keeps, and the keys.", "Это адреса, которые он хранит, и ключи."))
        return "open" if bad else "proved", [*bad, *good, *rest], list(dict.fromkeys([*paths, *how])), list(dict.fromkeys(names))

    def code(self, p: Part):
        if p.part["codeFixed"]:
            return "proved", [T("The code never changes, by anyone.", "Код не меняет никто и никогда.")], [], ["reachable"]
        rule = p.rules.get("code")
        if rule and rule["status"] == "shown":
            m = self.who_words(self.r, rule["who"])
            if not rule["who"]:
                return "proved", [T("The code never changes.", "Код никогда не меняется.")], [], [rule["name"]]
            v, text, paths, names = self.who_only(p, rule["who"], T(f"Only {m} replaces the code.", f"Код меняет только {m}."), [rule["name"]], ("code",))
            return v, [*text, T("What a new code would do nobody knows: all these answers are about the time before.",
                                "Что будет делать новый код, неизвестно: все эти ответы — о времени до его смены.")], paths, names
        return "open", [T("On these paths the code is replaced, and the tool does not see that only someone named in the data can ask for it.",
                          "На этих путях код меняется, и инструмент не видит, что попросить об этом может только тот, кто назван в данных.")], (
            rule["paths"] if rule else []), []

    def outside(self) -> list[str]:
        """What any external message does, in the way for large codes."""
        return [q["id"] for q in self.r["paths"] if q["id"] == "any-ext"]

    INSIDE = ("Of internal messages this says nothing: they bring TON for their own gas, but a contract can pay beyond that, for gas or for what it sends, a little each time. "
              "Whether this one does was not looked at.",
              "О внутренних сообщениях это не говорит ничего: на свой газ они приносят тонкоины сами, но контракт может доплачивать за газ или за то, что отправляет, "
              "понемногу каждый раз. Так ли это здесь, не проверено.")

    def gas(self):
        """Who makes the account pay for the gas of an external message: of the runs that fail too (`RunsPay`), so not of a part."""
        rules = {x["topic"]: x for x in self.r.get("gas", [])}
        signed, counted = rules.get("pays"), rules.get("payscounted")
        if not signed:
            return "unseen", [T("Who makes the contract pay for an external message was not looked at.",
                                "Кто заставляет контракт платить за внешнее сообщение, не проверено.")], [], []
        if signed["status"] != "shown":
            return ("open", [T("The contract accepts an external message, and from then on pays for it, before the tool sees that it is signed with "
                               "a key of the data: then anyone can make it pay, with messages that fail, until nothing is left.",
                               "Контракт принимает внешнее сообщение и с этого момента платит за него раньше, чем инструмент видит, что оно подписано "
                               "ключом из данных: тогда заставить его платить сообщениями, которые падают, может кто угодно, пока не кончатся деньги.")],
                    signed["paths"] or self.outside(), [])
        names = [signed["name"]]
        if signed.get("none") or not signed["who"]:
            return "proved", [T("The contract never pays for an external message.", "За внешние сообщения контракт не платит никогда."), T(*self.INSIDE)], [], names
        m = self.who_words(self.r, signed["who"]).replace("a message signed", "signed").replace("сообщение с подписью", "с подписью")
        text = [T(f"The contract pays for an external message only if it is {m}, also when the message then fails.",
                  f"Контракт платит за внешнее сообщение, только если оно {m}, — и тогда, когда сообщение потом падает.")]
        if counted and counted["status"] == "shown":
            names.append(counted["name"])
            text.append(T(f"And only if it carries the counter {self.field_of(self.r, counted['place'])}.",
                          f"И только если оно несёт счётчик {self.field_of(self.r, counted['place'])}."))
        if not self.full:
            return "unseen", [*text, T("That is proved. But the tool did not follow every path of the code, so who can change the key is not known.",
                                       "Это доказано. Но инструмент прошёл не все пути кода, поэтому кто может сменить ключ, неизвестно.")], [], names
        weak, paths = self.weak(self.full, signed["who"])
        if weak:
            return "open", [*text, *weak], paths, names
        # what a run does after it has paid is no theorem, only what the tool met
        codes = self.r.get("failsPaid", [])
        sends = [p["id"] for p in self.r["paths"] if p["kind"] == "external" and not p["quiet"]]
        if not codes and not sends:
            return "proved", [*text, T(*self.INSIDE)], [], names
        how = ([T("fails", "падает") + (T(" with the code ", " с кодом ") + ", ".join(c for c in codes if c != "?") if set(codes) - {"?"} else "")] if codes else []) + (
            [T("cannot send a message it was told to, as when the money is short", "не может отправить сообщение, которое ему велено, — например, не хватает денег")]
            if sends else [])
        return ("open", [*text, T("That is proved. One way is left: if the contract accepts a signed message and then " + T(" or ", " или ").join(how) +
                                  ", nothing is saved, its counter neither, and anyone can send the same message again, each time at the contract's expense, "
                                  "until it expires. The signer can avoid it by not signing such messages; the code does not.",
                                  "Это доказано. Остаётся один путь: если контракт принял подписанное сообщение, а потом " + T(" or ", " или ").join(how) +
                                  ", ничего не сохраняется, и счётчик тоже, и то же сообщение может прислать снова кто угодно, каждый раз за счёт контракта, "
                                  "пока оно не истечёт. Избежать этого может тот, кто подписывает: код этого не делает.")], sends, names)

    AGAIN = ("Internal messages are not meant: whoever sends one can send the same again, and it works again; so does a notice of another contract "
             "(of tokens that came) if that one sends it twice.",
             "Речь не о внутренних сообщениях: такое же отправитель может послать снова, и оно снова сработает; сработает и повторное уведомление другого контракта "
             "(о пришедших жетонах), если тот пришлёт его дважды.")

    def replay(self, p: Part):
        verdict, text, paths, names = self.repeated(p)
        return verdict, [*text, T(*self.AGAIN)] if verdict == "proved" else text, paths, names

    def repeated(self, p: Part):
        inside = [q["id"] for q in self.r["paths"] if q["kind"] == "internal" and q.get("signature")]
        ext, rule = p.rules.get("external"), p.rules.get("replay")
        if ext and ext.get("idle"):
            verdict, paths, names = "proved", [], [ext["name"]]
            text = [T("An external message changes nothing and makes the contract send nothing: there is nothing to use twice.",
                      "Внешнее сообщение ничего не меняет и ничего не заставляет отправить: повторять нечего.")]
        elif ext and ext.get("none"):
            verdict, text, paths, names = "proved", [T("The contract accepts no external message: there is none to use twice.",
                                                       "Контракт не принимает внешних сообщений: повторять нечего.")], [], [ext["name"]]
        elif ext and self.r["probe"].get("large"):
            return ("unseen", [T("The contract takes signed external messages. Whether one can be used twice was not looked at: in a code of this size the tool does "
                                 "not look for the counter.",
                                 "Контракт принимает подписанные внешние сообщения. Может ли одно сработать дважды, не проверено: в коде такого размера "
                                 "инструмент счётчик не ищет.")], [], [])
        elif rule and rule["status"] == "shown":
            verdict, paths, names = "proved", [], [rule["name"], "no_replay"]
            text = [T(f"Each carries the counter in {self.field_of(self.r, rule['place'])}, which then grows and never becomes smaller.",
                      f"Каждое несёт счётчик из {self.field_of(self.r, rule['place'])}, а тот после этого растёт и никогда не уменьшается.")]
        else:
            return ("open", [T("On these paths an external message takes effect, and the tool finds no counter in the data that it must carry and that then grows. "
                               "The contract may guard it another way (a list of messages seen, a time limit): the tool does not know these.",
                               "На этих путях внешнее сообщение срабатывает, а счётчика в данных, который оно обязано нести и который после этого растёт, "
                               "инструмент не нашёл. Контракт может защищаться иначе (список виденных сообщений, срок): таких способов инструмент не знает.")],
                    rule["paths"] if rule else self.outside(), [])
        within = p.rules.get("inside")
        if inside and within and within["status"] == "shown":
            weak, more = self.weak(p, within["who"])
            text.append(T("The same holds of a signed message that comes inside an internal one.", "То же верно для подписанного сообщения внутри внутреннего."))
            return ("open" if weak else verdict), [*text, *weak], more, [*names, within["name"], "no_replay_inside"]
        if inside:
            return ("unseen", [T("Of external messages it is proved. ", "О внешних сообщениях доказано. ") + text[0],
                               T(f"But the contract also reads signatures in internal messages ({', '.join(inside[:6])}): whether one of these can be used twice was not looked at.",
                                 f"Но подписи контракт читает и во внутренних сообщениях ({', '.join(inside[:6])}): может ли такое сработать дважды, не проверено.")],
                    [], names)
        return verdict, text, paths, names


def limits() -> list[str]:
    """What none of the answers covers, for the first screen."""
    return [
        T("**Who holds the key.** If it was stolen, or its owner signs something harmful, all of this stays true and the money is gone.",
          "**У кого ключ.** Если его украли или владелец подписал вредное, всё сказанное остаётся верным, а денег нет."),
        T("**Tokens and balances.** The tokens of a contract lie in other contracts, its token wallets, and move by its messages: the second question. What it counts in its own data "
          "(balances, reserves, prices) is a field like any other: the third.",
          "**Жетоны и балансы.** Жетоны контракта лежат в других контрактах, его кошельках, и двигаются его сообщениями: об этом второй вопрос. То, что он считает в своих "
          "данных (балансы, резервы, цены), — такие же поля, как все: о них третий."),
        T("**Other currencies** a message can carry besides TON (extra currencies) were not looked at.",
          "**Другие валюты**, которые сообщение может нести кроме тонкоинов (extra currencies), не проверялись."),
        T("**Money that is stuck.** That the owner can always get it out is not stated.",
          "**Застрявшие деньги.** Что владелец всегда сможет их забрать, не утверждается."),
        T("**Other contracts** it talks to, and whether prices and sums are right.",
          "**Другие контракты**, с которыми он общается, и верно ли он считает цены и суммы."),
        T("**The start.** The answers are about a contract of this code from the moment its data has the form below, until it is deleted; the "
          "code of the account must be this one.",
          "**Начало.** Ответы — о контракте с этим кодом, начиная с данных того вида, что ниже, и до его удаления; код счёта должен быть именно этот."),
    ]

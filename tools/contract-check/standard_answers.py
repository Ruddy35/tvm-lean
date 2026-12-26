"""The first screen of the page of `contract-check --standard` (standard_page.py), for a person who does not program: can a
stranger take its TON, give orders in its name (move its tokens, mint, pay out), change the owner or the key, replace the
code, use a signed message twice, burn its TON on the fees of external messages.

A question asks what the theorem behind the answer `proved` says, no more: a reader takes the sentence at its word. What lies next to
it and is not shown (tokens, balances in the data, fees of internal messages) is said beside the answer.

Each answer is one of four:

* `proved`: no, and the rules named say so, theorems of the module checked by the kernel, over every kind of transaction;
* `if`: the rules are proved, but what a reader takes from the sentence needs something besides, which stands in the same line: "proved, but only if ..." (standard_rests.py);
* `open`: not proved, with the paths of the code on which the tool does not see what would forbid it;
* `unseen`: not looked at, or not to the end: nothing follows, neither good nor bad.

An answer that is not `proved` is read as "a hole was found" unless it says first that it is not (`means`); and its reader wants to know what to look at
(`look`). The words never say that a stranger can do something: nothing here shows that he can, only what the tool did not see checked.

A stranger is whoever the data does not name: a rule `only a message of X` answers nothing if a stranger can make himself X.
So an answer that rests on a key or an address of the data is `proved` only if what is written there is itself shown to
change by such messages only (`Part.safe`)."""

from __future__ import annotations

import json

import standard_names
import standard_orders as O
import standard_rests
from standard_claims import Claim, claim, keyed  # noqa: E402
from words import T

# those who are nobody in particular: what they may do is open to everybody
OPEN = ("op", "bounced", "anybody", "anyExternal", "anyInternal")
# what of a rule means everybody, whatever the operation
ALL = ("anybody", "anyInternal")
TOPICS = ("ton", "orders", "owner", "code", "replay", "gas")


def norm(x):
    return json.loads(json.dumps(x))


def title(topic: str) -> str:
    return {"ton": T("Can a stranger take its TON?", "Может ли посторонний забрать его тонкоины (TON)?"),
            "orders": T("Can a stranger give orders in its name (move its tokens, mint, pay out)?",
                        "Может ли посторонний распоряжаться от его имени (двигать жетоны, выпускать их, выплачивать)?"),
            "owner": T("Can a stranger change the owner or the key?", "Может ли посторонний сменить владельца или ключ?"),
            "code": T("Can a stranger replace the code?", "Может ли посторонний подменить код?"),
            "replay": T("Can a signed message be used twice?", "Может ли подписанное сообщение сработать дважды?"),
            "gas": T("Can a stranger burn its TON on fees with external messages?", "Может ли посторонний сжечь его тонкоины на комиссиях внешними сообщениями?")}[topic]


def label(verdict: str, topic: str = "") -> str:
    return {"proved": T("No, proved", "Нет, доказано"),
            "if": T("Proved, but only if", "Доказано, но только если"),
            "open": T("Not proved", "Не доказано"),
            "unseen": T("Not looked at", "Не проверено")}[verdict]


def means(verdict: str) -> str:
    """What an answer that is not `proved` says, before anything else."""
    return {"proved": "",
            "if": T("The answer is *no* only under what stands here. The tool did not prove that it holds; look whether it does.",
                    "Ответ *нет* верен только при том, что здесь сказано. Что это так, инструмент не доказал: проверьте сами."),
            "open": T("This does not mean that a hole was found. It means that the tool could not confirm that this is safe.",
                      "Это не значит, что найдена дыра. Это значит, что инструмент не смог подтвердить, что здесь безопасно."),
            "unseen": T("The tool did not check this, or not to the end. Nothing follows, neither good nor bad.",
                        "Инструмент этого не проверял или проверил не до конца. Из этого ничего не следует, ни хорошего, ни плохого.")}[verdict]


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
        if i is not None and self.r["fields"][i]["kind"] in ("keys", "list"):
            return self.rules.get("data")  # (of a dictionary the field is a bit: what is in it changes with the data)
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
            if standard_names.any_chain((kind, x)):
                # (the same number in another workchain is another contract)
                out.append(("twin", None))
            if standard_names.configured((kind, x)):
                continue  # (who changes the configuration is said beside the answer: `standard_names.assumed`)
            if kind == "senderIn" or kind in standard_names.IN_CELL and standard_names.own_place((kind, x)) is None:
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "refs" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "refs"))
                continue
            if kind in O.SIBLINGS:
                # (whoever deploys one is it: the parts of its data that are free are his to choose)
                _, _, parts, refs = O.sibling(kind, x)
                if O.free_parts(parts, refs):
                    out.append(("sibling", None))
                # (its data hold a field of these data: who may change that one can have another contract taken for it)
                for q in O.init_parts(parts, refs):
                    if q[0] == "field":
                        out += self.unsafe([("sender", q[1])], seen)
                if kind == "siblingOf" and not any(q[0] in ("fieldIn", "data") for q in O.init_parts(parts, refs)):
                    continue  # (its own code, and nothing out of the references of the data)
                rest = self.rules["data"] if self.shown("data") else self.rules.get("rest")
                if not rest or rest["status"] != "shown" or kind != "sibling" and any(k in OPEN for k, _ in rest["who"]):
                    out.append((None, rest))
                elif "sibling" not in seen:
                    out += self.unsafe(rest["who"], (*seen, "sibling"))
                continue
            place = norm(standard_names.own_place((kind, x)))
            if standard_names.in_dictionary((kind, x)):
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
        # what to look at, if it is another thing than usual (`look`), and why the answer is open (`weak`); the paths on which it only answers (`answering`)
        self.hint, self.answered, self.why = "", [], set()
        # what the answer needs besides (`standard_rests.Condition`), as far as the question itself says it
        self.extra: list = []
        # whether the answer on replay rests on a counter (else nothing signed takes effect)
        self.counts = False
        self.replay_verdict: str | None = None
        full = next((p for p in r["parts"] if p["scope"] == "all" and p["proved"]), None)
        self.full = Part(r, full) if full else None
        self.large = bool(r["probe"].get("large"))
        self.halves = [p for p in r["parts"] if p["scope"] != "all" and p["proved"]]

    # each question: (verdict, sentences, paths, rules it rests on)

    def of(self, topic: str) -> dict:
        self.hint, self.answered, self.why, self.extra, self.counts = "", [], set(), [], False
        self.core: list[str] | None = None
        if topic == "gas":
            verdict, text, paths, names = self.gas()
        elif not self.full:
            verdict, text, paths, names = self.halved(topic)
        else:
            verdict, text, paths, names = getattr(self, topic)(self.full)
        # a name the configuration of the network says stands for whoever controls it, too
        who = self.who_in(names)
        text = [*text, *self.lists(who), *standard_names.assumed(who)]
        assert verdict != "proved" or isinstance(text[0], Claim), f"no theorem is known for: {text[0]}"
        needs = [*self.extra, *(standard_rests.Rests(self).of(topic, names if self.core is None else self.core) if verdict in ("proved", "open") else [])]
        hard, soft = [c for c in needs if c.hard], list({c.short: c for c in needs if not c.hard}.values())
        if verdict == "proved" and hard:
            verdict, text, self.hint = "open", [self.proved(text[0]), *(c.long for c in hard), *text[1:]], next((c.hint for c in hard if c.hint), "")
            paths = list(dict.fromkeys([*paths, *(x for c in hard for x in c.paths)]))
        elif verdict == "open":
            text, paths = [*text, *(c.long for c in hard)], list(dict.fromkeys([*paths, *(x for c in hard for x in c.paths)]))
        elif verdict == "proved" and soft:
            verdict, text = "if", [*text, *(c.long for c in soft if c.long)]
        remark = "; ".join([T("and only if ", "и только если ") * (i > 0) + c.short for i, c in enumerate(soft)]) if verdict == "if" else self.remark(topic, verdict, paths)
        if verdict == "if" and topic == "replay" and self.counts:
            remark = T("this account is meant, as long as it exists; and only if ", "речь об этом счёте, пока он существует; и только если ") + remark
        if verdict == "open" and names and soft:
            text = [*text, T("And what is proved here holds only if ", "А то, что здесь доказано, верно, только если ") + T("; and only if ", "; и только если ").join(c.short for c in soft) + "."]
        return {"topic": topic, "verdict": verdict, "text": text, "paths": paths, "rules": names, "remark": remark, "conditions": [c.short for c in soft] if verdict == "if" else [],
                "needs": list(dict.fromkeys(c.kind for c in needs)) if verdict in ("if", "open") else [],
                "look": (self.hint or self.reason() or self.look(topic)) if verdict == "open" else "", "answers": self.answered if topic == "orders" and verdict == "open" else []}

    def replayed(self) -> str:
        """The verdict on replay, for the answers that rest on a signature."""
        if self.replay_verdict is None:
            hint, extra, why, counts = self.hint, self.extra, self.why, self.counts
            self.extra = []
            verdict = self.replay(self.full)[0] if self.full else "unseen"
            self.replay_verdict = "if" if verdict == "proved" and self.extra else verdict
            self.hint, self.extra, self.why, self.counts = hint, extra, why, counts
        return self.replay_verdict

    def who_in(self, names: list[str]) -> list:
        """Those the rules an answer rests on name, and the rules those rest on: who may change a field says who may stand in it."""
        known = [x for p in self.r["parts"] for x in p["rules"]] + self.r.get("gas", [])
        out = [tuple(y) for x in known if x["name"] in names for y in x["who"]]
        if self.full and any(k not in OPEN and k != "clock" for k, _ in out):
            out += [tuple(y) for x in self.full.part["rules"] if x["status"] == "shown" and x["topic"] in ("field", "data") for y in x["who"]
                    if x["topic"] == "field" and any(standard_names.own_place(z) is not None and norm(standard_names.own_place(z)) == self.full.places[x["field"]] for z in out)]
        return out

    def lists(self, who: list) -> list[str]:
        """Who may change the lists of the data among `who`, if that is proved (if not, `weak` says it)."""
        mine = [w for w in who if standard_names.in_dictionary(w) and not standard_names.configured(w)]
        if not mine or not self.full or not self.full.shown("data") or any(k in OPEN for k, _ in self.full.rules["data"]["who"]):
            return []
        by = self.who_words(self.r, self.full.rules["data"]["who"], True)
        return [claim("list-told", f"Who may add to the list, or take from it: only {by}. That is proved.", f"Кто может добавить в список или убрать из него: только {by}. Это доказано.")]

    def reason(self) -> str:
        """What to read by hand if all that is left open is the will of one who is checked."""
        return {("passed",): T("is what it does then right? The sender is checked, but a token wallet writes whenever anybody sends the contract tokens.",
                               "верно ли то, что он тогда делает? Отправитель проверен, но кошелёк жетонов пишет каждый раз, когда кто угодно пришлёт контракту жетоны."),
                ("sibling",): T("what does the code of the other contract let anybody ask of this one? The sender is checked, but the code of that one is not.",
                                "чего код другого контракта позволяет требовать от этого? Отправитель проверен, а код того контракта нет.")}.get(tuple(self.why), "")

    def look(self, topic: str) -> str:
        """What to read by hand where the answer is open: one line, a question whose answer decides."""
        return {"ton": T("does the contract check who wrote before it sends, and how much it sends? If it does not, that is most likely a hole.",
                         "проверяет ли контракт, кто ему написал, прежде чем отправить, и сколько он отправляет? Если нет, это, скорее всего, дыра."),
                "orders": T("does the contract check who wrote and what he asks for, before it sends? To pay out is no hole by itself: an exchange, say, has to.",
                            "проверяет ли контракт, кто ему написал и чего он требует, прежде чем отправить? Сама по себе выплата не дыра: например, бирже положено выплачивать."),
                "owner": T("does the contract check who wrote before it changes these fields? If it does not, that is most likely a hole.",
                           "проверяет ли контракт, кто ему написал, прежде чем изменить эти поля? Если нет, это, скорее всего, дыра."),
                "code": T("does the contract check who wrote before it installs a new code? If it does not, that is a hole.",
                          "проверяет ли контракт, кто ему написал, прежде чем поставить новый код? Если нет, это дыра."),
                "replay": T("what else keeps the same message from working twice (a list of the messages seen, a time limit)? If nothing does, it works again.",
                            "что ещё не даёт одному сообщению сработать дважды (список виденных сообщений, срок)? Если ничто, оно сработает снова."),
                "gas": T("does the contract check the signature before it agrees to pay for the message?",
                         "проверяет ли контракт подпись до того, как соглашается платить за сообщение?")}[topic]

    @staticmethod
    def proved(x: Claim) -> str:
        """A sentence that is proved, beside others that are not: only one of standard_claims.py."""
        assert isinstance(x, Claim), f"no theorem is known for: {x}"
        return T("Proved: ", "Доказано: ") + (x if x[:1] in "`*" else x[0].lower() + x[1:])

    def remark(self, topic: str, verdict: str, paths: list[str]) -> str:
        """A few words beside the verdict in the table, where the verdict alone could be taken for more."""
        if verdict == "open" and not paths:
            return T(*self.UNSURE) + T("Why, and what to look at, stands below", "Почему и что посмотреть, сказано ниже")
        if topic == "orders" and verdict == "open":
            # (what is sent at the places to look at; not that a stranger can have it sent)
            ops = list(dict.fromkeys(o["op"] for i in paths for o in self.orders_of(i)))
            names = [f"`{O.short(o)}`" + (f" ({O.moves(o)})" if o in O.MOVES else "") for o in sorted(
                (o for o in ops if isinstance(o, int)), key=lambda o: (o not in O.MOVES, o in O.TELLS))]
            names += [T("plain payments", "простые переводы")] * (None in ops)
            if any(isinstance(o, str) for o in ops) or any(not self.orders_of(i) for i in paths):
                names.append(T("other messages", "другие сообщения") if names else T("what, the tool did not see", "что именно, инструмент не увидел"))
            return T(*self.UNSURE) + T("Look by hand at who can make it send ", "Посмотрите руками, кто может заставить его отправить ") + ", ".join(names[:3]) + (T(" and more", " и другое") if len(names) > 3 else "")
        if topic == "replay" and verdict == "proved" and self.counts:
            return T(*self.HERE)
        return T(*self.UNSURE) + T("Look at the places below by hand", "Посмотрите руками места ниже") if verdict == "open" else ""

    UNSURE = ("the tool could not confirm that it is safe. ", "инструмент не смог подтвердить, что это безопасно. ")
    HERE = ("at this account, as long as it exists", "на этом счёте, пока он существует")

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
                    # (an external message is of none but a signer; the clock sends none)
                    who = [w for w in p.rules[t]["who"] if (w[0] in (*standard_names.SIGNERS, "anyExternal", "anybody") if half["scope"] == "ext" else w[0] not in ("anyExternal", "clock"))]
                    text.append(keyed("part", what + T(" it is proved: ", " доказано: ") + {
                        "send": T("the contract sends only when told by ", "контракт отправляет что-либо, только если это ") + self.who_words(self.r, who, True)
                        if who else T("the contract sends nothing", "контракт ничего не отправляет"),
                        "to": T("what it sends goes to addresses of its data", "то, что он отправляет, идёт на адреса из его данных"),
                        "data": T("the data changes only by ", "данные меняет только ") + self.who_words(self.r, who, True)
                        if who else T("they do not change the data", "данных они не меняют"),
                        "code": T("the code changes only by ", "код меняет только ") + self.who_words(self.r, who, True)
                        if who else T("they do not change the code", "кода они не меняют"),
                        "replay": T("each needs the counter of the data, which then grows", "каждому нужен счётчик из данных, и он после этого растёт")}[t] + "."))
            if topic == "code" and half["codeFixed"]:
                text.append(keyed("part", what + T(" it is proved: they do not change the code.", " доказано: кода они не меняют.")))
        text.append(T("The tool did not follow every path of the code. So it says nothing here of the contract as a whole.",
                      "Инструмент прошёл не все пути кода. Поэтому о контракте целиком здесь ничего не сказано."))
        return "unseen", text, [], names

    def keeps(self, q: dict, place) -> bool:
        """Whether a path followed step by step puts the field at the place back (all of the data: no place)."""
        return q.get("dataKept", True) or place is not None and norm(place) in [norm(self.place(x)) for x in q.get("kept", [])]

    def passed_on(self, who: list, what: tuple, place=None) -> list[str]:
        """The paths on which one of `who` that the data name by an address does it at the word of others: a token wallet that tells of tokens that came.
        `place`: the field of the data asked about."""
        named = [norm(x) for x in who if x[0] in ("sender", "senderIn", "account")]
        does = lambda q: {"send": not q["quiet"], "data": not self.keeps(q, place), "code": not q.get("codeKept", True),
                          "more": not q["quiet"] and not (q.get("within") and q.get("once"))}
        return [q["id"] for q in self.r["paths"] if (
            q.get("via") in named and set(q["what"]) & set(what) if self.large else
            q["kind"] == "internal" and self.op_of(q["id"]) in O.PASSED_ON and any(does(q)[k] for k in what) and any(["sender", norm(self.place(s))] in named for s in q.get("from", [])))]

    @staticmethod
    def place(x):
        return [x["after"], x["part"]] if isinstance(x, dict) else x

    TWIN = ("It looks at the number of that account, not at its workchain. Anybody can deploy the same contract (its first code and data) in another workchain, where it has the same number. "
            "What that one can be made to ask for was not checked.",
            "Он смотрит на номер этого аккаунта, но не на воркчейн. Развернуть такой же контракт (с теми же начальными кодом и данными) в другом воркчейне может кто угодно, и номер у него "
            "будет тот же. Чего можно заставить требовать его, не проверено.")

    def weak(self, part: Part, who: list, what: tuple = ("data", "send", "code", "more"), place=None) -> tuple[list[str], list[str]]:
        """Why the authority `who` is not enough: the sentences and the paths."""
        text, paths = [], self.passed_on(who, what, place)
        self.why |= {"passed"} if paths else set()
        if paths:
            text.append(T("One of these writes at the word of others: a token wallet tells the contract that tokens (or an NFT) came, whoever sent them.",
                          "Кто-то из них пишет по чужой воле: кошелёк жетонов сообщает контракту о пришедших жетонах (или NFT), кто бы их ни прислал."))
        for place, rule in part.unsafe(who):
            self.why.add("sibling" if place == "sibling" else "open")
            if place in OPEN:
                paths += [q["id"] for q in self.r["paths"] if (q.get("op") == rule if place == "op" else q["id"] == "bounced" if place == "bounced" else
                                                               q["id"].startswith("any-")) and set(q.get("what", [])) & set(what)]
                text.append(T("For the operations below the tool did not see the contract check that one of those named in its data wrote. Until somebody has read them, take them for open to everybody.",
                              "Для операций ниже инструмент не увидел проверки, что пишет кто-то из названных в данных. Пока их никто не прочитал, считайте их открытыми для всех.") if place != "bounced" else
                            T("A message of its own that came back does it too. What is in one was not checked.",
                              "Это же делает и вернувшееся сообщение самого контракта. Что в нём, не проверено."))
                continue
            if place == "twin":
                text.append(T(*self.TWIN))
                paths += [q["id"] for q in self.r["paths"] if q["id"] == "twin" and set(q.get("what", [])) & set(what)]
                continue
            if place == "sibling":
                text.append(T("It also obeys another contract, by the code that one has (one it knows from its data, or its own). Anyone can deploy one, and choose its data where they are free. What that one then asks for is up to its code, "
                              "and that code was not checked here.",
                              "Он слушается и другого контракта, если у того нужный код (известный ему из своих данных или свой собственный). Развернуть такой может кто угодно, и свободную часть его данных он выберет сам. Чего тот потом потребует, "
                              "решает его код, а он здесь не проверен."))
                paths += [q["id"] for q in self.r["paths"] if (q.get("sibling") and set(q.get("what", [])) & set(what) if self.large else
                                                               q.get("siblings") and not q.get("from") and not q["quiet"] and "send" in what)]
                continue
            f = self.field_of(self.r, place) if place is not None else T("the references of the data", "ссылки данных")
            text.append(T(f"Who can change {f} is not proved. Whoever can, can take the place of the one who is asked.",
                          f"Кто может изменить {f}, не доказано. Кто может, тот может встать на место того, кого спрашивают."))
            paths += rule["paths"] if rule else []
        return list(dict.fromkeys(text)), list(dict.fromkeys(paths))

    def who_only(self, part: Part, who: list, good: str, names: list[str], what: tuple = ("send",)):
        text, paths = self.weak(part, who, what)
        return ("open" if text else "proved"), [self.proved(good) if text else good, *text], paths, names

    def ton(self, p: Part):
        """The TON its messages carry (`Tx.SendsBy`; `SendsTo`; `SendsBack`, `SendsWithin`, `SendsOnce`): not tokens, not fees."""
        rules = p.rules
        send = rules.get("send")
        few = p.shown("within") and p.shown("once")
        if p.shown("send") and not (self.large and few and send["who"]):
            if not send["who"]:
                return "proved", [claim("sends-nothing", "The contract never sends anything, to anybody.", "Контракт никому ничего не отправляет.")], [], [send["name"]]
            m = self.who_words(self.r, send["who"])
            return self.who_only(p, send["who"], claim("sends-told", f"Only {m} makes the contract send anything.", f"Отправить что-либо контракт заставляет только {m}."), [send["name"]])
        if p.shown("to"):
            to = rules["to"]
            who = [("sender", s) for s in to["places"]]
            f = ", ".join(self.field_of(self.r, s) for s in to["places"])
            good = claim("sends-to", f"Whoever sets off a payment, all of it goes to the address in {f}.", f"Кто бы ни вызвал отправку, всё идёт на адрес из {f}.")
            theirs = send["paths"] if send else []
            if all(self.harmless(o["op"]) for i in theirs for o in self.orders_of(i)):
                return self.who_only(p, who, good, [to["name"]])
            if not few:
                self.hint = T("whom do the orders sent there name to get the TON that are left over?", "кому приказы, которые туда уходят, велят отдать остаток тонкоинов?")
                return "open", [self.proved(good), T("But the message there is an order, and what comes of the TON in it is not proved. A token wallet gives what is left to whomever the order names.",
                                                     "Но сообщение туда — приказ, и что станет с тонкоинами в нём, не доказано. Кошелёк жетонов отдаёт остаток тому, кого приказ назовёт.")
                                ], theirs, [to["name"]]
        if all(p.shown(t) for t in ("back", "within", "once")) and all(x in rules["within"]["who"] + rules["once"]["who"] for x in rules["back"]["who"]):
            who = [x for t in ("back", "within", "once") for x in rules[t]["who"]]
            who = [x for i, x in enumerate(who) if x not in who[:i]]
            _, there = self.weak(p, who, ("send", "more"))
            v, text, paths, names = self.who_only(p, who, keyed("back-one-within", T("Whoever writes to it gets at most one message back, with no more TON than came with theirs.",
                                                                                     "Кто ему пишет, получает в ответ не больше одного сообщения, и тонкоинов в нём не больше, чем он прислал.") + self.but(who, there)),
                                                  [rules[t]["name"] for t in ("back", "within", "once")])
            return v, text, paths, names
        if few:
            who = rules["within"]["who"] + [x for x in rules["once"]["who"] if x not in rules["within"]["who"]]
            _, there = self.weak(p, who, ("more",))
            v, text, paths, names = self.who_only(p, who, keyed("one-within", T("For any message it gets it sends one at most, with no more TON than came.",
                                                                                "На любое сообщение он отправляет не больше одного своего, и тонкоинов в нём не больше, чем пришло.") + self.but(who, there)),
                                                  [rules[t]["name"] for t in ("within", "once")], ("more",))
            return v, [*text, T("What that message orders is another question of this page: orders in its name.", "Что это сообщение велит, — другой вопрос этой страницы: о распоряжениях от его имени.")], paths, names
        bad = [q for t in ("back", "within", "once") if t in rules for q in rules[t]["paths"]] or (send["paths"] if send else [])
        text = [T("In the places below the contract sends a message. The tool did not see that only someone named in its data can ask for it, nor that it only returns what came.",
                  "В местах ниже контракт отправляет сообщение. Инструмент не увидел, что попросить об этом может только тот, кто назван в данных, или что контракт лишь возвращает пришедшее.")]
        if all(p.shown(t) for t in ("back", "within")):
            self.hint = T("how many messages does it send back for one?", "сколько сообщений он отправляет в ответ на одно?")
            text = [self.proved(claim("back-within", "Each message goes back to whoever wrote, with no more TON than they sent.", "Каждое сообщение идёт обратно написавшему, и тонкоинов в нём не больше, чем он прислал.")),
                    T("But there may be several, and their sum is not proved.", "Но сообщений может быть несколько, и сумма не доказана.")]
        return "open", text, list(dict.fromkeys(bad)), []

    def those(self, who: list, paths: list[str]) -> str:
        """`who` in words: those the `paths` below speak of are not named one by one."""
        there = [self.paths[i] for i in paths if i in self.paths]
        siblings = sum(k in O.SIBLINGS for k, _ in who)

        def listed(k, x) -> bool:
            if k in O.SIBLINGS:
                return sum(bool(q.get("sibling")) for q in there) >= siblings
            i = {"bounced": "bounced", "anyExternal": "any-ext", "anyInternal": "any-int", "anybody": "any-tt"}.get(k)
            return k == "op" and any(q.get("op") == x for q in there) or i is not None and any(q["id"] == i for q in there)
        named = [w for w in who if not listed(*w)]
        below = [T("what is listed below", "то, что перечислено ниже")] if len(named) < len(who) else []
        return T(" and ", " и ").join(([self.who_words(self.r, named, True)] if named else []) + below)

    def but(self, who: list, paths: list[str] = ()) -> str:
        """The exceptions of a rule."""
        return T(" The exception: ", " Исключение: ") + self.those(who, list(paths)) + "." if who else ""

    def orders(self, p: Part):
        """What it sends at the word of others, whatever TON that carries (`Tx.SendsBy`; `Tx.SendsBack` with what the answers say as the tool saw it):
        the tokens of a contract are moved by messages with hardly any TON."""
        send, back = p.rules.get("send"), p.rules.get("back")
        if p.shown("send"):
            if not send["who"]:
                return "proved", [claim("sends-nothing", "The contract never sends anything, to anybody.", "Контракт никому ничего не отправляет.")], [], [send["name"]]
            m = self.who_words(self.r, send["who"])
            good = claim("sends-told", f"Only {m} makes the contract send anything.", f"Отправить что-либо контракт заставляет только {m}.")
            answering = self.answering(p)
            harmless = [n for n, l in answering.items() if all(self.harmless(o["op"]) for o in l)]
            text, paths = self.weak(p, [w for w in send["who"] if w[0] != "op" or w[1] not in answering], ("send",))
            if not text and not answering:
                return "proved", [good], [], [send["name"]]
            if not text and len(harmless) == len(answering):
                self.read_off()
                says = "; ".join(dict.fromkeys(o["words"][O.lang()] for n in harmless for o in answering[n]))
                return "proved", [good, claim("only-answers", "By these operations it only answers: ", "На эти операции он только отвечает: ") + ", ".join(f"`{O.op_words(n)}`" for n in harmless) + ". " + T(*self.ONLY),
                                  T(f"What it answers, as the tool read it off the code: {says}. That is no order by any standard it knows.",
                                    f"Что он отвечает, как инструмент прочёл по коду: {says}. По известным ему стандартам это не приказ.")], [], [send["name"], p.rules["back"]["name"]]
            m = self.those(send["who"], [*paths, *(q["id"] for q in self.r["paths"] if q.get("op") in answering)])
            self.answered = [q["id"] for q in self.r["paths"] if q.get("op") in answering]
            if not text:
                self.hint = T("is there a contract that sends such an operation and obeys the answer?", "есть ли контракт, который присылает такую операцию и слушается ответа?")
            good = claim("sends-told", f"Nothing makes the contract send anything but {m}.", f"Отправить что-либо контракт заставляет только {m}.")
            seen = [o for i in paths for o in self.orders_of(i)]
            elsewhere = [list(w) for w in p.rules["back"]["who"]] if p.shown("back") else None
            if elsewhere is not None and paths and all(["op", q.get("op")] not in elsewhere and "op" in q for q in self.r["paths"] if q["id"] in paths) and not any(k in ALL for k, _ in elsewhere):
                text += [self.proved(claim("only-answers", "By the operations below it sends only back to whoever wrote, but for those named above.",
                                       "По операциям ниже он отправляет только обратно написавшему, если это не кто-то из названных выше.")),
                         T("But a stranger can write through another contract, as a token wallet that tells of tokens that came. That one gets the answer, and may obey it.",
                           "Но посторонний может написать и через другой контракт, например через кошелёк жетонов, который сообщает о пришедших жетонах. Ответ получит тот, и может его послушаться.")]
            return "open", [self.proved(good), *text, *self.explained(seen)], paths, [send["name"]]
        theirs = send["paths"] if send else []
        seen = [o for i in theirs for o in self.orders_of(i)]
        if p.shown("to"):
            f = ", ".join(self.field_of(self.r, s) for s in p.rules["to"]["places"])
            return "open", [self.proved(claim("sends-to", f"All it sends goes to the address in {f}.", f"Всё, что он отправляет, идёт на адрес из {f}.")),
                            T("Who can make it send the messages below, the tool could not confirm.", "Кто может заставить его отправить сообщения ниже, инструмент не подтвердил."),
                            *self.explained(seen)], theirs, [p.rules["to"]["name"]]
        if p.shown("back"):
            good = keyed("sends-back", T("Whatever the contract sends goes back to whoever wrote, to no other contract.", "Контракт отвечает только написавшему и никакому другому контракту ничего не шлёт.") + self.but(back["who"]))
            weak, paths = self.weak(p, back["who"], ("send",)) if back["who"] else ([], [])
            if weak:
                return "open", [self.proved(good), *weak, *self.explained([o for i in paths for o in self.orders_of(i)])], paths, [back["name"]]
            # one who writes may be a contract that a stranger has made write: a token wallet that tells of tokens that came. It gets the answer, and could obey it.
            if not seen or not all(self.harmless(o["op"]) for o in seen):
                return ("open", [self.proved(good), T("But a stranger can write through another contract, as a token wallet that tells of tokens that came. That one gets the answer, and may obey it.",
                                                      "Но посторонний может написать и через другой контракт, например через кошелёк жетонов, который сообщает о пришедших жетонах. Ответ получит тот, и может его послушаться."),
                                 *self.explained(seen)], theirs, [back["name"]])
            says = "; ".join(dict.fromkeys(o["words"][O.lang()] for o in seen))
            self.read_off()
            return "proved", [good, T(f"What it answers, as the tool read it off the code: {says}. That is no order by any standard it knows.",
                                      f"Что он отвечает, как инструмент прочёл по коду: {says}. По известным ему стандартам это не приказ.")], [], [back["name"]]
        return ("open", [T("In the places below the contract sends a message. The tool did not see that only someone named in its data can ask for it.",
                           "В местах ниже контракт отправляет сообщение. Инструмент не увидел, что попросить об этом может только тот, кто назван в данных."), *self.explained(seen)],
                theirs, [])

    def harmless(self, op) -> bool:
        """Whether an answer with this operation is no order; a value of its own data is one if a stranger can write it there: it may be an operation."""
        return O.harmless(op) and not (op == "own" and self.moved(self.full)[0])

    def read_off(self) -> None:
        """The answers were read off the code: a condition of `orders`."""
        self.extra.append(standard_rests.Condition(
            "answers", T("nobody who writes to it takes its answers for orders (the tool read them off the code, that is no theorem)", "никто из пишущих ему не примет его ответы за приказы (инструмент прочёл их по коду, это не теорема)"),
            T("A stranger can write through another contract, and that one gets the answer.", "Посторонний может написать через другой контракт, и ответ получит тот.")))

    @staticmethod
    def explained(seen: list) -> list[str]:
        """Said once of all messages with the same operation, or with one that is in no standard."""
        ops = [o["op"] for o in seen]
        return list(dict.fromkeys(O.MOVES[n][1][O.lang()] for n in O.MOVES if n in ops)) + ([T(
            "Where an operation has no name, only a number, it is in no standard: what the contract that gets it then does, the tool does not know.",
            "Если у операции нет имени, только номер, она не из стандартов: что сделает получивший её контракт, инструмент не знает.")] if any(
                isinstance(n, int) and n not in O.MOVES and n not in O.TELLS for n in ops) else [])

    ONLY = ("Whoever sends such an operation, but for those named above, the contract changes nothing of its own, sends one message at most, only back to whoever wrote, "
            "and with no more TON than came.",
            "Кто бы ни прислал такую операцию, кроме названных выше, контракт ничего у себя не меняет, отправляет не больше одного сообщения, только обратно написавшему, "
            "и тонкоинов в нём не больше, чем пришло.")

    def answering(self, p: Part) -> dict[int, list]:
        """The operations by which the contract only answers whoever wrote, and the messages it answers with as the tool saw them: by an operation that is in the list of the
        senders, and in no list of those who change the data or the code, make it send more than came, several messages, or a message to somebody else. An answer the tool did not
        see, or one that moves something by a standard, is none: who wrote may be a token wallet."""
        rules = [p.rules.get(t) for t in ("data", "within", "once", "back")]
        if not all(x and x["status"] == "shown" for x in rules) or not (p.part["codeFixed"] or p.shown("code")):
            return {}
        others = [w for x in rules for w in x["who"]] + ([] if p.part["codeFixed"] else p.rules["code"]["who"])
        if any(k in ALL for k, _ in others):
            return {}
        out = {}
        for k, n in p.rules["send"]["who"]:
            seen = [o for q in self.r["paths"] if q.get("op") == n for o in self.orders_of(q["id"])] if k == "op" else []
            if seen and ["op", n] not in [list(w) for w in others] and not any(o["op"] == "?" or o["op"] in O.MOVES for o in seen):
                out[n] = seen
        return out

    def moved(self, p: Part) -> tuple[list[str], list[str]]:
        """What of the data a stranger can change as far as the tool sees, but for the owner and the keys: the fields in words, and the paths."""
        data = p.rules.get("data")
        if p.shown("data"):
            bad = [(k, x) for k, x in p.unsafe(data["who"]) if k in OPEN or k in ("sibling", "twin")]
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
                if kind in ("signer", "listed", "sender", *standard_names.IN_CELL) and (place := standard_names.own_place((kind, y))) is not None:
                    asked.append(norm(place))
        asked = [x for i, x in enumerate(asked) if x in p.places and x not in asked[:i]]
        named = [f for f in p.places if f in asked]
        others = [norm(f["place"]) for f in self.r["fields"] if f["kind"] == "addr" and norm(f["place"]) not in asked]
        return named, others

    def owner(self, p: Part):
        """The keys and addresses the contract asks for, and every address it keeps; and what else of the data others can change: it may be
        worth as much (a balance, a price)."""
        if p.shown("data") and not p.rules["data"]["who"]:
            return "proved", [claim("data-never", "The data of the contract never changes.", "Данные контракта никогда не меняются.")], [], [p.rules["data"]["name"]]
        named, others = self.asked(p)
        moved, how = self.moved(p)
        if moved:
            rest = [T("**Who can change the other data, the tool could not confirm**: ", "**Кто может менять остальные данные, инструмент не подтвердил**: ") + ", ".join(moved) + ".",
                    T("If a balance, a reserve or a price is kept there, it is worth money too. Whether the contract changes it rightly was not checked.",
                      "Если там лежат баланс, резерв или цена, это тоже деньги. Верно ли контракт их меняет, не проверено.")]
            if p.shown("data") and ("twin", None) in p.unsafe(p.rules["data"]["who"]):
                rest.append(T(*self.TWIN))
        elif p.shown("data"):
            rest = [claim("data-told", "The other data change only by those the data name, too.", "Остальные данные тоже меняют только те, кто назван в данных.")
                    if not any(standard_names.configured(x) for x in p.rules["data"]["who"]) else
                    claim("data-told", "The other data change only by those the data or the network's configuration name.", "Остальные данные меняют только те, кого называют данные или конфигурация сети.")]
        else:
            rest = []
        # the addresses in the references of the data: as good as the references
        inside = [w for x in p.part["rules"] for w in x["who"] if w[0] == "senderIn" or w[0] in standard_names.IN_CELL and w[1][0][0] == "data" and w[1][0][1]]
        if inside and not named and not others:
            t, q = self.weak(p, inside[:1], ("data",))
            text = claim("names-inside", "The addresses the contract asks for are in the references of its data.", "Адреса, о которых контракт спрашивает, лежат в ссылках его данных.")
            return ("open" if t else "proved"), [text, *t, *rest], list(dict.fromkeys([*q, *how])), [p.rules["data"]["name"]] if "data" in p.rules else []
        if not named and not others and not moved and p.shown("data") and any(standard_names.configured(x) for x in p.rules["data"]["who"]):
            m = self.who_words(self.r, p.rules["data"]["who"], True)
            return self.who_only(p, p.rules["data"]["who"], claim("data-told", f"It asks for no key and no address of its data. The data change only by {m}.",
                                                              f"О ключах и адресах из своих данных он не спрашивает. Данные меняет только {m}."), [p.rules["data"]["name"]], ("data",))
        if not named and not others:
            return ("open" if moved else "unseen", [T("The tool found no key and no address in the data that the contract asks for.",
                                 "Инструмент не нашёл в данных ни ключа, ни адреса, о которых контракт спрашивает."), *rest], how, [])
        good, bad, paths, names = [], [], [], []
        for s in named + others:
            rule, f = p.rule_of(s), self.field_of(self.r, s)
            if rule is None or rule["status"] != "shown":
                bad.append(T(f"Who can change {f}", f"Кто может изменить {f}") + ("" if s in named else T(" (an address the contract keeps)", " (адрес, который контракт хранит)")) +
                           T(", the tool did not see.", ", инструмент не увидел."))
                paths += rule["paths"] if rule else []
                continue
            names.append(rule["name"])
            if not rule["who"]:
                good.append(claim("field-never", f"{f} never changes.", f"{f} никогда не меняется."))
                continue
            good.append(claim("field-told", f"{f} changes only by {self.who_words(self.r, rule['who'], True)}.", f"{f} меняет только {self.who_words(self.r, rule['who'], True)}."))
            t, q = self.weak(p, rule["who"], ("data",), s)
            bad += t
            paths += q
        if inside:
            t, q = self.weak(p, inside, ("data",))
            bad += t
            paths += q
            good += [] if t else [claim("names-inside", "It also asks for addresses in the references of its data: these change only by those the data name.",
                                    "Он спрашивает и об адресах в ссылках своих данных: их меняют только те, кто назван в данных.")]
        if p.shown("data") and not moved:
            # (that says who changes the rest: the answer itself is about the fields)
            self.core = list(names)
            names.append(p.rules["data"]["name"])
        if good and not bad:
            good.append(T("These are the addresses and keys in its data that it checks who writes with.", "Это адреса и ключи из его данных, по которым он проверяет, кто пишет.")
                        if not others else T("These are the addresses and keys it keeps.", "Это адреса и ключи, которые он хранит."))
        return "open" if bad else "proved", [*bad, *([self.proved(x) for x in good] if bad else good), *rest], list(dict.fromkeys([*paths, *how])), list(dict.fromkeys(names))

    def code(self, p: Part):
        if p.part["codeFixed"]:
            return "proved", [claim("code-never", "The code never changes, by anyone.", "Код не меняет никто и никогда.")], [], ["reachable"]
        rule = p.rules.get("code")
        if rule and rule["status"] == "shown":
            if not rule["who"]:
                return "proved", [claim("code-never", "The code never changes.", "Код никогда не меняется.")], [], [rule["name"]]
            m = self.those(rule["who"], self.weak(p, rule["who"], ("code",))[1])
            v, text, paths, names = self.who_only(p, rule["who"], claim("code-told", f"Nothing replaces the code but {m}.", f"Код меняет только {m}."), [rule["name"]], ("code",))
            return v, [*text, T("What a new code would do nobody knows. All these answers hold until then.",
                                "Что будет делать новый код, неизвестно. Все эти ответы верны, пока код не сменили.")], paths, names
        return "open", [T("In the places below the code is replaced. The tool did not see that only someone named in the data can ask for it.",
                          "В местах ниже код меняется. Инструмент не увидел, что попросить об этом может только тот, кто назван в данных.")], (
            rule["paths"] if rule else []), []

    def outside(self) -> list[str]:
        """What any external message does, in the way for large codes."""
        return [q["id"] for q in self.r["paths"] if q["id"] == "any-ext"]

    INSIDE = ("This is about external messages: they come from outside the network, and the contract itself pays for them.",
              "Речь о внешних сообщениях: они приходят не от другого контракта, а извне сети, и платит за них сам контракт.")
    BEYOND = ("This says nothing of messages of other contracts: what these can make it pay, for gas or for what it sends, is no part of this answer.",
              "О сообщениях других контрактов здесь ничего не сказано: сколько он платит из-за них, за газ или за отправку, в этот ответ не входит.")

    def gas(self):
        """Who makes the account pay for the gas of an external message: of the runs that fail too (`RunsPay`), so not of a part."""
        rules = {x["topic"]: x for x in self.r.get("gas", [])}
        signed, counted = rules.get("pays"), rules.get("payscounted")
        if not signed:
            return "unseen", [T("Who makes the contract pay for an external message was not looked at.",
                                "Кто заставляет контракт платить за внешнее сообщение, не проверено.")], [], []
        if signed["status"] != "shown":
            return ("open", [T(*self.INSIDE), T("The tool did not see the contract check a signature by a key of its data before it agrees to pay for such a message.",
                                                "Инструмент не увидел, что контракт проверяет подпись ключом из своих данных до того, как соглашается платить за такое сообщение."),
                             T("Without that check anyone could make it pay for messages that fail, until its TON are gone.",
                               "Без такой проверки кто угодно мог бы заставить его платить за сообщения, которые падают, пока не кончатся тонкоины.")],
                    signed["paths"] or self.outside(), [])
        names = [signed["name"]]
        if signed.get("none") or not signed["who"]:
            return "proved", [claim("pays-never", "The contract never pays for an external message, one that comes from outside the network.", "За внешние сообщения, то есть пришедшие извне сети, контракт не платит никогда."),
                              T(*self.BEYOND)], [], names
        m = self.who_words(self.r, signed["who"]).replace("a message signed", "signed").replace("сообщение с подписью", "с подписью")
        text = [claim("pays-signed", f"The contract pays for an external message, one that comes from outside the network, only if it is {m}. That holds of messages that fail, too.",
                  f"За внешнее сообщение, то есть пришедшее извне сети, контракт платит, только если оно {m}. Это верно и для сообщений, которые падают.")]
        if counted and counted["status"] == "shown":
            names.append(counted["name"])
            text.append(claim("pays-counted", f"It pays only if the message also carries the counter {self.field_of(self.r, counted['place'])}.",
                          f"Платит он, только если сообщение несёт ещё и счётчик {self.field_of(self.r, counted['place'])}."))
        if not self.full:
            return "unseen", [*map(self.proved, text), T("But the tool did not follow every path of the code, so who can change the key is not known.",
                                                         "Но инструмент прошёл не все пути кода, поэтому кто может сменить ключ, неизвестно.")], [], names
        weak, paths = self.weak(self.full, signed["who"])
        if weak:
            self.hint = T("who can change the key?", "кто может сменить ключ?")
            return "open", [*map(self.proved, text), *weak], paths, names
        # what a run does after it has paid is no theorem, only what the tool met
        codes = self.r.get("failsPaid", [])
        sends = [p["id"] for p in self.r["paths"] if p["kind"] == "external" and not p["quiet"]]
        if not codes and not sends:
            return "proved", [*text, T(*self.BEYOND)], [], names
        how = ([T("fails", "падает") + (T(" with the code ", " с кодом ") + ", ".join(c for c in codes if c != "?") if set(codes) - {"?"} else "")] if codes else []) + (
            [T("cannot send a message it was told to, as when the money is short", "не может отправить сообщение, которое ему велено, — например, не хватает денег")]
            if sends else [])
        self.hint = T("can a signed message fail after the contract has agreed to pay for it, and can it then be sent again?",
                      "может ли подписанное сообщение упасть уже после того, как контракт согласился платить, и можно ли прислать его снова?")
        return ("open", [*map(self.proved, text),
                         T("One way is not closed. Say the contract accepts a signed message and then " + T(" or ", " или ").join(how) + ". Then nothing is saved, its counter neither.",
                           "Один путь не закрыт. Допустим, контракт принял подписанное сообщение, а потом " + T(" or ", " или ").join(how) + ". Тогда ничего не сохраняется, и счётчик тоже."),
                         T("The same message could then be sent again by anyone, each time at the contract's expense, until it expires.",
                           "Тогда то же сообщение мог бы прислать снова кто угодно, каждый раз за счёт контракта, пока оно не истечёт."),
                         T("The one who signs can avoid that by not signing such messages. The code itself does not prevent it.", "Избежать этого может тот, кто подписывает: не подписывать такого. Сам код этому не мешает.")],
                sends, names)

    AGAIN = ("This is not about messages of other contracts: whoever sends one can send the same again, and it works again. So does a notice that tokens came, if the token wallet sends it twice.",
             "Речь не о сообщениях других контрактов: отправитель может прислать такое же снова, и оно снова сработает. Сработает и повторное уведомление о пришедших жетонах, если кошелёк пришлёт его дважды.")

    def replay(self, p: Part):
        verdict, text, paths, names = self.repeated(p)
        others, within = self.r.get("otherSignatures"), p.rules.get("inside")
        if others and verdict == "proved" and not (within and within["status"] == "shown"):
            return "unseen", [self.proved(text[0]), T(f"But the code also checks signatures in a way the tool does not follow (`{'`, `'.join(others)}`). Whether a message of another contract signed so can be used twice was "
                                                      "not checked.",
                                                      f"Но код проверяет подписи и способом, который инструмент не прослеживает (`{'`, `'.join(others)}`). Может ли сообщение другого контракта с такой подписью "
                                                      "сработать дважды, не проверено.")], [], names
        return verdict, [*text, *(self.exactly() if self.counts else []), T(*self.AGAIN)] if verdict == "proved" else text, paths, names

    def exactly(self) -> list[str]:
        """What `twice` means: at this account, and while it exists."""
        out = [T("**This is about this account, as long as it exists.** At another account of the same key the same message may work once more. And an account that was deleted and is deployed anew begins with the "
                 "counter of its first day: then what was signed since works again.",
                 "**Речь об этом счёте, пока он существует.** На другом счёте с тем же ключом то же сообщение может сработать ещё раз. А счёт, который был удалён и развёрнут заново, начинает со счётчика "
                 "первого дня: тогда всё подписанное с тех пор сработает снова.")]
        if (self.r.get("evidence") or {}).get("destroy"):
            out.append(T("A stranger may be able to have this account deleted: see the question about the owner.", "Посторонний, возможно, может добиться удаления этого счёта: об этом — в вопросе о владельце."))
        return out

    def counter_signed(self, rule: dict) -> tuple[list[str], str]:
        """Whether the counter is in what is signed: the sentence and the verdict, or a condition (`extra`)."""
        f, self.counts = self.field_of(self.r, rule["place"]), True
        if rule.get("signed"):
            return [], "proved"
        if rule.get("signed") is False:
            self.hint = T("what of the message is signed: the counter, too?", "что в сообщении подписано: счётчик тоже?")
            return [T(f"**But the counter is not signed.** The signature does not cover the place of the message where the number of {f} stands. Whoever has a signed message can write the next number there and send it again: "
                      "the signature stays good.",
                      f"**Но счётчик не подписан.** Подпись не покрывает то место сообщения, где стоит число из {f}. У кого есть подписанное сообщение, тот может вписать следующее число и прислать его снова: подпись останется верной.")], "open"
        self.extra.append(standard_rests.Condition("counter", T("the signature covers the counter in the message", "подпись покрывает и счётчик в сообщении"),
                                                   T("If it does not, whoever has a signed message can write the next number there and send it again. The tool did not see what is signed.",
                                                     "Если нет, у кого есть подписанное сообщение, тот может вписать следующее число и прислать его снова. Что подписано, инструмент не увидел.")))
        return [], "proved"

    def repeated(self, p: Part):
        inside = [q["id"] for q in self.r["paths"] if q["kind"] == "internal" and q.get("signature")]
        ext, rule = p.rules.get("external"), p.rules.get("replay")
        if ext and ext.get("idle"):
            verdict, paths, names = "proved", [], [ext["name"]]
            text = [claim("outside-idle", "A message from outside the network changes nothing here and makes the contract send nothing: there is nothing to use twice.",
                      "Сообщение извне сети здесь ничего не меняет и ничего не заставляет отправить: повторять нечего.")]
        elif ext and ext.get("none"):
            verdict, text, paths, names = "proved", [claim("outside-none", "The contract accepts no message from outside the network: there is none to use twice.",
                                                       "Контракт не принимает сообщений извне сети: повторять нечего.")], [], [ext["name"]]
        elif ext and not rule and self.r["probe"].get("large"):
            return ("unseen", [T("The contract takes signed messages from outside the network. Whether one can be used twice was not checked: the tool did not follow every such message to its end.",
                                 "Контракт принимает подписанные сообщения извне сети. Может ли одно сработать дважды, не проверено: не каждое такое сообщение инструмент проследил до конца.")], [], [])
        elif rule and rule["status"] == "shown":
            verdict, paths, names = "proved", [], [rule["name"], "no_replay"]
            text = [claim("counter", f"Each carries the counter in {self.field_of(self.r, rule['place'])}. The counter then grows and never becomes smaller.",
                      f"Каждое несёт счётчик из {self.field_of(self.r, rule['place'])}. Счётчик после этого растёт и никогда не уменьшается.")]
            more, verdict = self.counter_signed(rule)
            text = [self.proved(text[0]), *more] if more else text
        else:
            return ("open", [T("In the places below a message from outside the network takes effect. The tool found no counter in the data that it must carry and that then grows.",
                               "В местах ниже сообщение извне сети срабатывает. Счётчика в данных, который оно обязано нести и который после этого растёт, инструмент не нашёл."),
                             T("The contract may guard it another way. The tool does not know other ways.", "Контракт может защищаться иначе. Других способов инструмент не знает.")],
                    rule["paths"] if rule else self.outside(), [])
        within = p.rules.get("inside")
        if inside and within and within["status"] == "shown":
            weak, more = self.weak(p, within["who"])
            text.append(keyed("counter-inside", T("The same holds of a signed message that another contract brings.", "То же верно для подписанного сообщения, которое принёс другой контракт.") + (
                T(f" (All but for {self.who_words(self.r, within['who'], True)}: such a message needs no counter, and the tool met no signature that is checked in one.)",
                  f" (Кроме такого: {self.who_words(self.r, within['who'], True)}. Ему счётчик не нужен, и подписи в нём инструмент не встретил.)") if within["who"] else "")))
            loose, v = self.counter_signed(within)
            return ("open" if weak or v == "open" else verdict), [*text, *loose, *weak], more, [*names, within["name"], "no_replay_inside"]
        if inside and within:
            return "open", [self.proved(text[0]),
                            T("But the contract also reads signatures in messages of other contracts. The tool did not see that such a message needs the counter of the data, which then grows.",
                              "Но подписи контракт читает и в сообщениях других контрактов. Инструмент не увидел, что такому сообщению нужен счётчик из данных и что он после этого растёт.")], within["paths"], names
        if inside:
            return ("unseen", [self.proved(text[0]),
                               T(f"But the contract also reads signatures in messages of other contracts ({', '.join(inside[:6])}). Whether one of these can be used twice was not checked.",
                                 f"Но подписи контракт читает и в сообщениях других контрактов ({', '.join(inside[:6])}). Может ли такое сработать дважды, не проверено.")],
                    [], names)
        return verdict, text, paths, names


def limits() -> list[str]:
    """What none of the answers covers, for the first screen."""
    return [
        T("**A stolen key.** If the key is stolen, or its owner signs something harmful, all of this stays true and the money is gone.",
          "**Украденный ключ.** Если ключ украли или владелец сам подписал вредное, всё сказанное остаётся верным, а денег нет."),
        T("**Tokens and balances.** The tokens lie in other contracts, its token wallets, and move by its messages: that is the question about orders in its name. Balances, reserves and "
          "prices it counts in its own data: that is the question about the owner.",
          "**Жетоны и балансы.** Жетоны лежат в других контрактах, его кошельках, и двигаются его сообщениями: это вопрос о распоряжениях от его имени. Балансы, резервы и цены он считает "
          "в своих данных: это вопрос о владельце."),
        T("**Other currencies** a message can carry besides TON (extra currencies) were not checked.",
          "**Другие валюты**, которые сообщение может нести кроме тонкоинов (extra currencies), не проверялись."),
        T("**Money that is stuck.** Whether the owner can always get it out was not checked.",
          "**Застрявшие деньги.** Всегда ли владелец сможет их забрать, не проверено."),
        T("**Other contracts, prices, sums.** Whether the contracts it talks to are sound, and whether it counts rightly, was not checked.",
          "**Другие контракты, цены, суммы.** Исправны ли контракты, с которыми он общается, и верно ли он считает, не проверено."),
        T("**The start and the end.** The answers hold of an account with exactly this code, whose data had the form described in the details at the start, until it is deleted or frozen (as when its TON are used up). "
          "Deployed anew it begins with its first data.",
          "**Начало и конец.** Ответы верны для счёта с этим самым кодом, данные которого вначале имели вид, описанный в подробностях, пока он не удалён и не заморожен (например, когда кончились тонкоины). "
          "Развёрнутый заново, он начинает с первых своих данных."),
        T("**Rent.** The account pays for its storage as long as it exists, whoever writes to it: with few TON of its own it runs dry in the end.",
          "**Плата за хранение.** Счёт платит за хранение, пока существует, кто бы ему ни писал: если тонкоинов мало, они когда-нибудь кончатся."),
    ]

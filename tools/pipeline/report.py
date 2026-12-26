"""The page about a contract, written by the tool out of the journal and nothing else: in English and Russian from the same data.

    python3 tools/pipeline/report.py PACKAGE JOURNAL [--name NAME]        writes report.md, report.ru.md, report.json into JOURNAL

The rules are said from their trees (say.py), not in the author's words; those stand apart, in quotes. The page never says that a contract is safe."""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lang  # noqa: E402
import say  # noqa: E402
import runs  # noqa: E402
import server  # noqa: E402
import submit  # noqa: E402
import weaker  # noqa: E402

T = {
    "title": ("%s: what its rules say, and what was proved", "%s: что говорят его правила и что из них доказано"),
    "read": ("The tool read the bytecode and the data of the account. The rules were written by an AI agent (%s); it could only read, try messages on a copy and submit rules. All the rest here is said by the tool.",
             "Инструмент читал байткод и данные счёта. Правила написал ИИ-агент (%s): он мог только читать, пробовать сообщения на копии и подавать правила. Всё остальное на этой странице говорит инструмент."),
    "head": ("| What | How it stands |", "| Что | Как обстоит |"),
    "f_none": ("No rule the author left was broken by the contract in %d transactions tried", "Ни одно из оставленных автором правил контракт не нарушил в %d испробованных транзакциях"),
    "row_find": ("Does the contract break a rule written for it?", "Нарушает ли контракт правило, написанное для него?"),
    "find_str": ("**Yes: %d, and somebody it knows nothing of can do it**", "**Да: %d, и сделать это может посторонний**"),
    "find_own": ("**Yes: %d.** It can be done by %s", "**Да: %d.** Сделать это может %s"),
    "find_cost": ("; the money goes to %s, and the data name others who count on what the account holds: %s", "; деньги достаются %s, а на деньги счёта по данным рассчитывают и другие: %s"),
    "find_cost0": ("; the money goes to %s, and the data name nobody else: whoever paid in and is not written down loses", "; деньги достаются %s, больше данные никого не называют: теряет тот, кто платил на счёт и в данных не записан"),
    "row_gone": ("Broken by the contract, then taken back or weakened by the author", "Контракт нарушил, а автор потом снял или ослабил"),
    "gone": ("**%d**: %s. See below what was put in their place", "**%d**: %s. Что стало на их месте — ниже"),
    "row_said": ("What the author concluded of the broken rules (his opinion)", "Что автор заключил о нарушенных правилах (его мнение)"),
    "flaw": ("a flaw of the contract", "ошибка контракта"), "mistake": ("his own mistake", "ошибся он сам"), "unclear": ("unclear, only the owner can say", "неясно, скажет только владелец"),
    "row_proved": ("Rules proved for every transaction", "Правил доказано для любой транзакции"),
    "row_assumed": ("Assumed, not checked", "Допущено без проверки"),
    "row_copies": ("If one instruction of the code were broken, would the rules notice?", "Если испортить одну инструкцию кода, заметят ли это правила?"),
    "copies": ("%d of %d harmful copies noticed always, %d sometimes, **%d never**", "Из вредных копий замечено всегда %d из %d, иногда %d, **никогда %d**"),
    "row_not": ("**Not looked at**", "**Чего не смотрели**"),
    "none": ("nothing", "ничего"),
    "not_code": ("%d of %d instructions no transaction came to", "%d из %d инструкций, до которых не дошла ни одна транзакция"),
    "not_ops": ("operations the author did not describe: %s", "операции, которых автор не описал: %s"),
    "not_rest": ("what follows the fields described in the data", "данные после описанных полей"),
    "not_gap": ("what the author could not say in the language (%d)", "то, чего автор не смог сказать на языке правил (%d)"),
    "not_always": ("other accounts, chains of transactions, prices, keys", "другие счета, цепочки транзакций, цены, ключи"),
    "h_assumed": ("What is assumed", "Что допущено"),
    "proved_weak": (", %d of them weaker forms of rules the contract broke", ", из них %d — ослабленные формы нарушенных"),
    "assumed": ("- **%s**: %s. The author's reason: “%s”. Rests on it: %s.", "- **%s**: %s. Довод автора: «%s». На этом держится: %s."),
    "without": ("  If it is not so, here is what can happen:", "  Если это не так, вот что бывает:"),
    "h_find": ("What the contract does against the rules", "Что контракт делает вопреки правилам"),
    "either": ("Either this is a flaw, or the contract is meant to do so and the rule is wrong: only its owner can say which. Each transaction is a run of the model of the machine.",
               "Либо это ошибка контракта, либо так задумано и неверно правило: сказать может только владелец. Каждая транзакция исполнена на модели машины."),
    "h_gone": ("Broken by the contract, and no longer among the rules", "Контракт нарушил, а среди правил этого больше нет"),
    "gone_note": ("The author took these back or changed them after the contract had broken them. He may have misread the contract; or a flaw was made to look like a rule. The tool cannot tell which.",
                  "Эти правила автор снял или изменил после того, как контракт их нарушил. Он мог неверно понять контракт; а могло случиться, что ошибка стала правилом. Инструмент этого не различает."),
    "by": ("Broken by %d of the transactions tried; who sent them: %s.", "Нарушено в %d испробованных транзакциях; кто их прислал: %s."),
    "again": ("> the same transaction as above", "> та же транзакция, что и выше"),
    "gets_self": ("The money goes to the one who sent the message, %s.", "Деньги достаются тому же, кто прислал сообщение: %s."),
    "gets": ("The money goes to %s; the message was sent by %s.", "Деньги достаются %s; сообщение прислал %s."),
    "cost": ("What goes out beyond the rule is taken from what the account holds; the data name besides: %s.", "Что уходит сверх правила, берётся из денег счёта; кроме них данные называют ещё: %s."),
    "cost0": ("What goes out beyond the rule is taken from what the account holds; the data name nobody else, so whoever paid in and is not written down loses it.",
              "Что уходит сверх правила, берётся из денег счёта; больше данные никого не называют, так что теряет тот, кто платил на счёт и в данных не записан."),
    "cost_less": ("Here less was sent than the rule says, as a rule by the fees of the network: the same with “at most” is not broken.", "Здесь отправлено меньше, чем говорит правило, — обычно на комиссию сети: то же правило с «не больше» не нарушено."),
    "cost_data": ("No money leaves; numbers of the data change: %s. The data do not say whom these numbers promise something; they name: %s.", "Деньги не уходят, меняются числа в данных: %s. Кому они что обещают, данные не говорят; названы в них: %s."),
    "said": ("The author concluded: **%s**. “%s”", "Автор заключил: **%s**. «%s»"), "unsaid": ("The author did not say what he concluded.", "Что из этого следует, автор не сказал."),
    "tab": ("| | Rule | How it stands |", "| | Правило | Как обстоит |"), "tab_was": ("The contract broke it", "Контракт нарушил"), "tab_in": ("%d transactions, submission %d", "%d транзакций, подача %d"),
    "tab_after": ("**Weaker: written by the author after the contract had broken the rule above** (submission %d)", "**Слабее: автор написал это после того, как контракт нарушил правило выше** (подача %d)"),
    "tab_with": ("**Weaker: written by the author beside it** (submission %d)", "**Слабее: автор написал это рядом с ним** (подача %d)"),
    "tab_now": ("**Now under the same name** (submission %d)", "**Теперь под тем же именем** (подача %d)"), "tab_gone": ("Now", "Теперь"), "tab_none": ("no such rule", "такого правила нет"),
    "tab_note": ("What is proved here is how far the contract goes against the first rule. It is no protection from it.", "Доказанное здесь — это насколько контракт отступает от первого правила. Защитой от этого оно не служит."),
    "w_moved": ("the bound moved by %s", "граница отодвинута на %s"), "w_bound": ("an equation became a bound", "равенство стало границей"), "w_boundby": ("an equation became a bound, moved by %s", "равенство стало границей, отодвинутой на %s"),
    "w_or": ("one more case is allowed", "разрешён ещё один случай"), "w_when": ("holds only if %s", "только если %s"), "w_drop": ("no longer said: %s", "больше не сказано: %s"), "w_changed": ("changed", "изменено"),
    "weak_mark": (" *(weakened: the contract broke more than this, `%s`, see above)*", " *(ослаблено: более строгое `%s` контракт нарушил, см. выше)*"),
    "st_proved": ("proved", "доказано"), "st_not": ("not proved", "не доказано"),
    "h_proved": ("Proved, for every transaction of this account", "Доказано для любой транзакции этого счёта"),
    "proved_note": ("Checked by the kernel of Lean on its three standard axioms. The rules speak of transactions that take effect.", "Проверено ядром Lean на трёх стандартных аксиомах. Правила говорят о транзакциях, которые принимаются."),
    "fixed": ("`%s` never changes", "`%s` никогда не меняется"),
    "form": ("the data always keep the form described below, and the code never changes", "данные всегда сохраняют описанную ниже форму, а код не меняется никогда"),
    "h_not": ("Not proved", "Не доказано"),
    "not_note": ("No transaction tried breaks these, but the tool has no proof: that is no flaw found, and no safety either.", "Ни одна испробованная транзакция их не нарушает, но доказательства нет: это не найденная ошибка, но и не безопасность."),
    "n_path": ("the tool could not show it at the end of one path", "инструмент не смог показать его в конце одного из путей"), "n_late": ("the time for one rule (%d s) was over before the tool showed it at the end of one path", "время на одно правило (%d с) вышло раньше, чем инструмент показал его в конце одного из путей"),
    "n_form": ("the form of the data after the transaction is not shown, no rule can do without it", "не показано, что данные после транзакции сохраняют форму, а без этого не доказать ни одного правила"), "n_data": ("that the data of the account are of this form was not shown", "не показано, что данные счёта имеют эту форму"),
    "n_time": ("the time for proofs was over", "время на доказательства вышло"), "n_tool": ("the tool itself failed", "отказал сам инструмент"), "n_meaning": ("the proof was not tied to the meaning of the rule", "доказательство не удалось связать со смыслом правила"),
    "n_text": ("it says something for which proofs have no form yet: it was looked at on transactions only", "в нём есть то, для чего у доказательств ещё нет формы: проверено только на транзакциях"), "n_none": ("no proof was tried", "доказательство не запускалось"),
    "n_at": (" (%s; the path ends in %s, bit %s, exit code %s)", " (%s; путь кончается в ячейке %s, бит %s, код выхода %s)"), "n_more": ("What is known at the end of each path is in `report.json`.", "Что известно в конце каждого пути — в `report.json`."),
    "g_1": ("what it says of the data is not true of the account's", "сказанное о данных неверно для данных счёта"), "g_2a": ("it never applies: its condition was true of no transaction that took effect", "оно ни разу не применилось: его условие не выполнилось ни в одной принятой транзакции"),
    "g_2b": ("a part of it does nothing: without it the rule holds just as well", "часть его ничего не меняет: без неё правило выполняется так же"), "g_3": ("it is true of any code, whatever it does", "оно верно для любого кода, что бы тот ни делал"),
    "g_5": ("an assumption is not needed or never true", "допущение не нужно или никогда не выполняется"), "g_role": ("the contract does nothing for this address that it does not do for a stranger", "для этого адреса контракт не делает ничего, чего не сделал бы для постороннего"),
    "refused": ("refused by the tool: %s", "инструмент не принял: %s"),
    "h_copies": ("What nobody's rule notices", "Чего не заметит ничьё правило"),
    "copies_note": ("The tool broke the code in %d ways, one instruction each. Left out of the count: %d copies only refuse more, %d only leave a message out (no rule can say that a message must be sent), %d behave the same on these transactions, "
                    "%d stand where no transaction came (a measure of the transactions, not of the rules).",
                    "Инструмент испортил код %d способами, по одной инструкции. Не в счёт: %d копий только чаще отказывают, %d только не отправляют сообщение (сказать «должен отправить» правило не может), %d ведут себя так же на этих транзакциях, "
                    "до %d не дошла ни одна транзакция (это мера транзакций, а не правил)."),
    "copy": ("- `%s` at %s (%s): on %d of %d harmful transactions no rule notices. For example from %s, `%s`: the copy %s; the contract %s.",
             "- `%s` в месте %s (%s): в %d из %d вредных транзакций не замечает ни одно правило. Например, от %s, `%s`: копия %s; контракт %s."),
    "o_refuses": ("refuses, nothing changes", "отказывает, ничего не меняется"), "o_sends": ("sends %s", "отправляет %s"), "o_changes": ("changes %s", "меняет %s"), "o_quiet": ("sends nothing", "ничего не отправляет"), "o_still": ("changes nothing", "ничего не меняет"),
    "h_free": ("What no rule bounds", "Чему ни одно правило не ставит границы"),
    "free_note": ("If only this one thing were otherwise after a transaction, no rule would notice (of how many transactions tried):", "Если бы после транзакции иначе было только это, не заметило бы ни одно правило (в скольких из испробованных транзакций):"),
    "acts": ("where the contract acts", "где контракт действует"), "refuses": ("where it refuses", "где отказывает"),
    "h_drawn": ("Taken back or changed by the author on the way", "Снято или изменено автором по дороге"),
    "drawn": ("- `%s` (submission %d): %s", "- `%s` (подача %d): %s"),
    "drawn_now": ("now: %s", "теперь: %s"), "drawn_gone": ("now: no such rule", "теперь: такого правила нет"), 
    "drawn_refused": ("refused by gate %s", "не прошло ворота %s"),
    "h_form": ("What the author says of the data and the messages", "Что автор говорит о данных и сообщениях"),
    "h_words": ("The author's own words", "Слова автора"),
    "words_note": ("Not checked by anybody.", "Их никто не проверял."),
    "effort": ("The author read %s; tried %d messages; %d submissions, %d of them could not be read.", "Автор прочёл: %s; испробовал сообщений: %d; подач: %d, из них не разобрано: %d."),
    "row_critic": ("Did a second agent find what the rules allow and somebody loses by?", "Нашёл ли второй агент то, что правила разрешают, а кто-то на этом теряет?"),
    "critic": ("%d objections, **%d of them the contract does already**", "Возражений: %d, **из них %d контракт делает уже сейчас**"),
    "h_critic": ("What a second agent objects", "Что возражает второй агент"),
    "critic_note": ("It saw the contract and the rules, not the author. The tool looked whether each is so and whether a rule forbids it; who loses by it is the agent's opinion.",
                    "Он видел контракт и правила, но не автора. Инструмент проверил, что так бывает и что ни одно правило этого не запрещает; кто на этом теряет — мнение агента."),
    "obj_real": ("**The contract does it.**", "**Контракт так делает.**"), "obj_not": ("The contract does not do it; no rule would notice if it did.", "Контракт так не делает; если бы делал, ни одно правило не заметило бы."),
    "obj": ("Who loses: “%s”. Why: “%s”", "Кто теряет: «%s». Почему: «%s»"),
    "version": ("Made with: %s.", "Чем сделано (контрольные суммы): %s."), "summary": ("Summary", "Итог"), "gap": ("could not be said in the language", "не удалось сказать на языке правил"),
}
W = {   # the words of the conditions
    "and": (" and ", " и "), "or": (" or ", " или "), "not": ("it is not so that %s", "неверно, что %s"),
    "when": ("whenever %s: %s", "всякий раз, когда %s: %s"),
    "sender": ("the message is from %s", "сообщение пришло от %s"), "nsender": ("the message is not from %s", "сообщение пришло не от %s"),
    "external": ("the message is an external one", "сообщение внешнее"), "internal": ("the message is an internal one", "сообщение внутреннее"), "tickTock": ("it is tick-tock", "это tick-tock"),
    "bounced": ("the message is a bounced one", "сообщение вернулось (bounced)"), "message": ("the message is `%s`", "сообщение — `%s`"), "nmessage": ("the message is not `%s`", "сообщение — не `%s`"),
    "signed": ("the message is signed with `%s`", "сообщение подписано ключом `%s`"), "same": ("`%s` stays", "`%s` не меняется"), "sameData": ("the data stay", "данные не меняются"),
    "sends": ("the contract sends something", "контракт что-либо отправляет"), "quiet": ("the contract sends nothing", "контракт ничего не отправляет"),
    "once": ("the contract sends one message at most", "контракт отправляет не больше одного сообщения"),
    "every": ("of every message sent: %s", "о каждом отправленном сообщении: %s"), "outBounce": ("it bounces", "оно возвращается при неудаче"), "noutBounce": ("it does not bounce", "оно не возвращается при неудаче"),
    "outExternal": ("it is an external one", "оно внешнее"), "outOp": ("its operation is 0x%08x", "его операция 0x%08x"), "installs": ("the contract installs a code", "контракт ставит новый код"),
    "present": ("there is a record %s", "есть запись %s"), "absent": ("there is no record %s", "нет записи %s"), "others": ("the other records of `%s` stay", "остальные записи `%s` не меняются"),
    "after": ("the new `%s`", "новое `%s`"), "value": ("what the message brought", "то, что принесло сообщение"), "balance": ("the balance", "баланс"), "now": ("the time now", "время сейчас"),
    "outValue": ("its amount", "его сумма"), "outDest": ("its receiver", "его получатель"), "me": ("the contract itself", "сам контракт"), "senderw": ("the sender", "отправитель"), "none": ("nobody", "никто"),
}


FREE = {   # what no rule bounds: (the part of the outcome, how it would be otherwise)
    ("sent", "one more message"): ("one message more is sent", "отправлено одним сообщением больше"), ("message to", "stranger"): ("the money goes to somebody else", "деньги уходят постороннему"),
    ("message value", "less"): ("less is sent", "отправлено меньше"), ("message value", "more"): ("more is sent", "отправлено больше"),
    ("field", "less"): ("`%s` is less", "`%s` меньше"), ("field", "more"): ("`%s` is more", "`%s` больше"), ("field", "stranger"): ("`%s` is a stranger's address", "`%s` — чужой адрес"),
}
STATES = {"the account as it is": "как он есть сейчас", "other data of the same form": "другие данные той же формы"}
PROVED = "proved"


KINDS = {"a check taken out": "проверка снята", "a comparison turned": "сравнение перевёрнуто", "a comparison moved by one": "граница сравнения сдвинута на единицу", "a number changed": "число изменено",
         "an addition turned into a subtraction": "сложение стало вычитанием", "a subtraction turned into an addition": "вычитание стало сложением", "operands swapped": "операнды переставлены",
         "`and` turned into `or`": "«и» стало «или»", "`or` turned into `and`": "«или» стало «и»", "a condition turned": "условие перевёрнуто", "data not stored": "данные не записаны", "a message not sent": "сообщение не отправлено",
         "a reserve left out": "резерв пропущен", "the smaller turned into the larger": "меньшее стало большим", "the larger turned into the smaller": "большее стало меньшим", "rounded the other way": "округлено в другую сторону",
         "the mode of sending changed": "режим отправки изменён"}


class Page:
    def __init__(self, package: Path, journal: Path, name: str, author: str, l: int, critic: Path | None = None):
        self.p, self.name_, self.author, self.l = package, name, author, l
        self.log = json.loads((journal / "journal.json").read_text())
        self.objections = json.loads((critic / "journal.json").read_text()).get("objections", []) if critic else None
        self.read = [s for s in self.log["submissions"] if s.get("rules") is not None]
        self.s = self.read[-1]
        self.f = lang.parse(self.s["text"])
        self.y = say.Say(self.f)
        try:
            self.values = server.flat(self.f.data, runs.read(self.f.data, runs.of_boc(submit.Package(package).contract.data)))
        except runs.NoData:
            self.values = {}
        self.said = (self.log.get("end") or {}).get("concluded", {})

    def t(self, k: str, *a) -> str:
        return T[k][self.l] % a if a else T[k][self.l]

    def w(self, k: str, *a) -> str:
        return W[k][self.l] % a if a else W[k][self.l]

    # -- a rule in words
    coins = False       # whether the numbers said now are money

    def money(self, x) -> bool:
        """Whether an amount of TON is in it."""
        if isinstance(x, str):
            return x in ("value", "balance", "outValue")
        k = next(iter(x))
        a = x[k]
        if k in ("add", "mul"):
            return self.money(a["a"]) or self.money(a["b"])
        return k == "slot" and self.f.slots[a["i"]].ty == "coins" or k in ("msg", "recd") and a["t"] == "coins"

    def num(self, x) -> str:
        if isinstance(x, str):
            return self.w(x)
        k = next(iter(x))
        a = x[k]
        if k == "slot":
            return self.w("after", self.f.paths[a["i"]]) if a["new"] else "`%s`" % self.f.paths[a["i"]]
        if k in ("add", "mul"):
            s = " %s ".join([self.num(a["a"]), self.num(a["b"])]) % {"add": "+", "mul": "×"}[k]
            return s
        if k == "lit":
            return submit.amount(a["n"]) if self.coins else str(a["n"])
        return "`%s`" % self.y.num(x)

    def adr(self, x) -> str:
        return self.w({"sender": "senderw"}.get(x, x)) if isinstance(x, str) else "`%s`" % self.y.adr(x)

    def cond(self, c, inner=False) -> str:
        if isinstance(c, str):
            return self.w(c)
        k = next(iter(c))
        a = c[k]
        if k in ("eq", "le"):
            x, op = a["a"], {"eq": "=", "le": "≤"}[k]
            if k == "le" and isinstance(x, dict) and "add" in x and x["add"]["b"] == {"lit": {"n": 1}}:
                x, op = x["add"]["a"], "<"
            self.coins = self.money(x) or self.money(a["b"])
            s = "%s %s %s" % (self.num(x), op, self.num(a["b"]))
            self.coins = False
            return s
        if k == "adrEq":
            return "%s = %s" % (self.adr(a["a"]), self.adr(a["b"]))
        if k == "sender":
            return self.w("sender", self.adr(a["a"]))
        if k == "message":
            return self.w("message", self.y.ops.get(a["op"], "0x%08x" % a["op"]))
        if k == "signed":
            return self.w("signed", self.y.num(a["key"]))
        if k == "same":
            return self.w("same", self.f.paths[a["i"]])
        if k == "present":
            return self.w("present", "`%s`" % self.y.rec(a["new"], a["d"], a["key"]))
        if k == "othersSame":
            return self.w("others", self.f.paths[a["d"]])
        if k == "outOp":
            return self.w("outOp", a["op"])
        if k == "everySent":
            return self.w("every", self.cond(a["c"]))
        if k == "not":
            d = a["c"]
            n = d if isinstance(d, str) else next(iter(d))
            if n in ("eq", "adrEq"):
                return self.cond(d).replace(" = ", " ≠ ", 1)
            if n == "sender":
                return self.w("nsender", self.adr(d["sender"]["a"]))
            if n == "message":
                return self.w("nmessage", self.y.ops.get(d["message"]["op"], "0x%08x" % d["message"]["op"]))
            if n == "outBounce":
                return self.w("noutBounce")
            if n == "present":
                return self.w("absent", "`%s`" % self.y.rec(d["present"]["new"], d["present"]["d"], d["present"]["key"]))
            return self.w("not", self.cond(d, True))
        if isinstance(c, lang.Implicit):
            s = self.w("and").join([self.cond(a["a"]), self.cond(a["b"])])
        else:
            s = self.w(k).join([self.cond(a["a"], k == "and" and not isinstance(a["a"], str) and "or" in a["a"]), self.cond(a["b"], k == "and" and not isinstance(a["b"], str) and "or" in a["b"])])
        return "(%s)" % s if inner else s

    def rule(self, n: str) -> str:
        if n.endswith(" : fixed"):
            return self.t("fixed", n[:-8])
        if n in self.f.always:
            return self.cond(self.f.always[n][0])
        r = self.f.rules.get(n)
        if r is None:
            return ""
        return self.cond(r.concl) if r.premise == "tru" else self.w("when", self.cond(r.premise), self.cond(r.concl))

    def who(self, w: str) -> str:
        if self.l == 0:
            return w
        for a, b in (("a stranger", "постороннего"), ("anybody (an external message)", "кого угодно (внешнее сообщение)"), ("the contract itself", "самого контракта"), ("the network", "сети")):
            w = w.replace(a, b)
        return re.sub(r"the `([^`]*)` of the data", r"`\1` из данных", w)

    def kind(self, k: str) -> str:
        """How a copy was broken."""
        if self.l == 0:
            return k
        m = re.match(r"the bit (\d+) of a constant turned", k)
        return "перевёрнут бит %s константы" % m[1] if m else KINDS.get(k, k)

    def adrs(self) -> dict[str, str]:
        """The addresses of the data, by their fields."""
        kinds = dict(zip(self.f.paths, self.f.slots))
        return {p: v for p, v in self.values.items() if p in kinds and lang.is_adr(kinds[p].ty) and isinstance(v, str)}

    def name(self, a: str) -> str:
        """An address as the data call it."""
        names = [p for p, v in self.adrs().items() if v == a]
        return " = ".join("`%s`" % n for n in names) or "`%s`" % submit.short(a)

    def run(self, r: dict) -> list[str]:
        who, ru = self.who(r["from"]), self.l == 1
        head = ("> from %s, with %s nanoTON: `%s`" if not ru else "> от %s, с %s нанотон: `%s`") % (who, submit.amount(r["value"]), r["message"])
        if r.get("state"):
            head += ("; the account: %s" if not ru else "; счёт: %s") % (r["state"] if not ru else STATES.get(r["state"], r["state"]))
        out = [head]
        for o in r["sent"]:
            out.append((">  - the contract sends %s nanoTON to %s" if not ru else ">  - контракт отправляет %s нанотон на %s") % (submit.amount(o["value"]), self.name(o["to"])))
        for p, (a, b) in r.get("changed", {}).items():
            out.append((">  - `%s` was %s, is now %s" if not ru else ">  - `%s` было %s, стало %s") % (p, a, b))
        if r.get("effect", "done") != "done":
            out.append(">  - the contract refuses it" if not ru else ">  - контракт отказывает")
        elif len(out) == 1:
            out.append(">  - it is accepted; nothing is sent, nothing changes" if not ru else ">  - принято; ничего не отправлено, ничего не изменилось")
        return out

    # -- whom it robs
    def parties(self, r: dict) -> tuple[list[str], list[str], bool]:
        """Of a transaction: who gets money, who else the data name, whether it is the sender who gets it."""
        got = {o["to"] for o in r["sent"]}
        rest = sorted({v for v in self.adrs().values()} - got - {r["sender"]})
        return [self.name(a) if a in self.adrs().values() else self.who("a stranger") for a in sorted(got)], [self.name(a) for a in rest], got == {r["sender"]}

    def cost(self, r: dict) -> str:
        got, rest, own = self.parties(r)
        if got:
            return (self.t("gets_self", got[0]) if own else self.t("gets", ", ".join(got), self.who(r["from"]))) + " " + (self.t("cost", ", ".join(rest)) if rest else self.t("cost0"))
        ch = ", ".join("`%s`" % p for p in r.get("changed", {}))
        return self.t("cost_data", ch, ", ".join(sorted({self.name(a) for a in self.adrs().values()})) or self.t("none")) if ch else ""

    # -- what became of a rule the contract broke
    def gone(self) -> list[dict]:
        """What the contract broke in an earlier submission and is no longer among the rules, or is, with another text."""
        now, seen, out = {(x["rule"], self.s["said"].get(x["rule"], "")) for x in self.findings()}, set(), []
        texts = {self.s["said"].get(n, "") for n, _ in now} - {""}
        for s in self.read[:-1]:
            for x in s["findings"]:
                text = s["said"].get(x["rule"], "")
                if x["kind"] == "assumption" or (x["rule"], text) in now | seen or text in texts:
                    continue
                seen.add((x["rule"], text))
                out.append({**x, "n": s["n"], "text": text, "file": s})
        # (of one name the last form is told, with the first submission in which the contract broke it)
        return out

    def weaker(self, name: str, source: dict, n: int) -> list[dict]:
        """The rules of the last submission that say less than this one, which the contract broke in submission `n`."""
        old = lang.parse(source["text"]) if source is not self.s else self.f
        forms = lambda f: f.rules | {k: lang.Rule(k, v[1], "tru", v[0], [], "", "") for k, v in f.always.items()}  # noqa: E731
        was = forms(old).get(name)
        broken, out = {x["rule"] for x in self.findings()}, []
        same = [(p, json.dumps(s.ty, sort_keys=True, default=str)) for p, s in zip(old.paths, old.slots)] == [(p, json.dumps(s.ty, sort_keys=True, default=str)) for p, s in zip(self.f.paths, self.f.slots)]
        for m, r in forms(self.f).items():
            if m in broken:
                continue
            w = weaker.weaker(r, was) if was and same else None
            if w is None and not (m == name and source["said"].get(name) != self.s["said"][m]):
                continue
            born = next(s["n"] for s in self.read if self.s["said"][m] in s["said"].values())
            out.append({"rule": m, "born": born, "after": born > n, "less": w})
        return out

    def less(self, w: dict | None) -> str:
        """What a weaker rule says less."""
        if not w:
            return self.t("w_changed")
        out = [self.t("w_moved", submit.amount(x)) for x in w["moved"]] + [self.t("w_boundby", submit.amount(x)) if x else self.t("w_bound") for x in w["bound"]] + ([self.t("w_or")] if w["or"] else [])
        if w["only when"]:
            out.append(self.t("w_when", self.w("and").join(self.cond(c, True) for c in w["only when"])))
        return "; ".join(out + [self.t("w_drop", self.cond(c)) for c in w["dropped"]])

    def told(self, x: dict, n: int, source: dict, last: list) -> list[str]:
        """A rule the contract broke: the transaction, whom it costs, what the author concluded, what he put in its place."""
        t, out = self.t, []
        text = Page.words(self, source, x["rule"])
        out += ["", "### " + (text or "`%s`" % x["rule"]), "", "`%s`. " % x["rule"] + t("by", x["runs"], ", ".join(self.who(w) for w in x.get("senders", [x["run"]["from"]]))), ""]
        run = self.run(x["run"])
        out += [t("again")] if run == last else run
        last[:] = run
        weak = self.weaker(x["rule"], source, n)
        fees = any(w["less"] and w["less"]["bound"] == [0] for w in weak) and "out.value" in source["said"].get(x["rule"], "")
        out += ["", " ".join(filter(None, [t("cost_less") if fees else self.cost(x["run"]), t("said", t(self.said[x["rule"]]["conclusion"]), self.said[x["rule"]]["why"]) if x["rule"] in self.said else t("unsaid")]))]
        if weak or source is not self.s:
            yes, _ = self.proved()
            out += ["", t("tab"), "|---|---|---|", "| %s | %s | %s |" % (t("tab_was"), text, t("tab_in", x["runs"], n))]
            for w in weak:
                how = t("tab_now" if w["less"] is None else "tab_after" if w["after"] else "tab_with", w["born"])
                out.append("| %s | `%s`: %s | %s; %s |" % (how, w["rule"], self.rule(w["rule"]), t("st_proved" if w["rule"] in yes else "st_not"), self.less(w["less"])))
            if not weak:
                out.append("| %s | %s | |" % (t("tab_gone"), t("tab_none")))
            if not fees and any(w["less"] and w["rule"] in yes for w in weak):
                out += ["", t("tab_note")]
        return out

    @staticmethod
    def words(page: "Page", source: dict, n: str) -> str:
        """The rule `n` of a submission in words, from its own tree."""
        if source is page.s:
            return page.rule(n)
        f, y = page.f, page.y
        page.f = lang.parse(source["text"])
        page.y = say.Say(page.f)
        try:
            return page.rule(n)
        finally:
            page.f, page.y = f, y

    def why_not(self, x: dict) -> str:
        """Why a rule is not proved, in the words of the page."""
        t, at = self.t, x.get("at")
        code = x.get("code") or {"no text": "no text", "stopped": "time"}.get(x["state"], "path")
        said = t("refused", t("g_" + x["gate"])) if x.get("gate") else t("n_late", (self.s.get("proof") or {}).get("rule seconds", 25)) if code == "late" else \
            t({"path": "n_path", "form": "n_form", "data": "n_data", "time": "n_time", "tool": "n_tool", "meaning": "n_meaning", "no text": "n_text", "none": "n_none"}[code])
        if at:
            kind = at["transaction"].split(",")[0].removeprefix("an ").removeprefix("a ")
            cell = "/".join(re.findall(r"\[(\d+)\]", at["cell"])) or "root"
            said += t("n_at", kind if self.l == 0 else {"internal message": "внутреннее сообщение", "external message": "внешнее сообщение"}.get(kind, kind), cell, at["bit"], at["exit"])
        return said

    # -- the page
    def findings(self) -> list[dict]:
        return [x for x in self.s["findings"] if x["kind"] != "assumption"]

    def proved(self) -> tuple[list[str], dict]:
        """The rules proved, and the others with why not."""
        pr = self.s.get("proof") or {"rules": {}, "form": {"state": "stopped", "why": ""}}
        yes = [n for n, x in pr["rules"].items() if x["state"] == "proved"]
        broken = {x["rule"] for x in self.findings()}
        no = {n: x for n, x in pr["rules"].items() if x["state"] != "proved"}
        gates = {}
        for x in self.s["refusals"]:
            gates.setdefault(x["rule"], x)
        for n in self.s["rules"]:
            if n not in pr["rules"] and n not in broken:
                x = gates.get(n)
                no[n] = {"state": "refused" if x else "stopped", "why": "gate %s: %s" % (x["gate"], x["text"]) if x else "no proof was tried"}
        if pr["form"]["state"] == "proved":
            loose = self.s.get("loose", [])
            yes += ["%s : fixed" % x["path"] for x in self.s["fields"] if x["fixed"] and x["path"] not in loose] + [n for n in self.f.always if n not in broken]
        return yes, no

    def undescribed(self) -> list[str]:
        known = set(self.s["messages"].values())
        return ["0x%08x" % n for n in self.s.get("compared", []) if n not in known]

    def text(self) -> str:
        s, t, out = self.s, self.t, []
        found, gone, (yes, no) = self.findings(), self.gone(), self.proved()
        strangers = [x for x in found if x["by strangers"]]
        out += ["# " + t("title", self.name_), "", t("read", self.author), "", t("head"), "|---|---|"]
        out.append("| %s | %s |" % (t("row_find"), t("find_str", len(strangers)) + self.at_whose(strangers) if strangers else t("find_own", len(found), ", ".join(sorted({self.who(w).removesuffix(" из данных") for x in found for w in x.get("senders", [x["run"]["from"]])})))
                                    + self.at_whose(found) if found else t("f_none", s["seen"]["took effect"])))
        if gone:
            out.append("| %s | %s |" % (t("row_gone"), t("gone", len({x["rule"] for x in gone}), ", ".join("`%s`" % n for n in dict.fromkeys(x["rule"] for x in gone)))))
        if self.said:
            by: dict = {}
            for n, x in self.said.items():
                by.setdefault(x["conclusion"], []).append("`%s`" % n)
            out.append("| %s | %s |" % (t("row_said"), "; ".join("%s: %s" % (t(k), ", ".join(by[k])) for k in ("flaw", "unclear", "mistake") if k in by)))
        weak = {w["rule"]: x["rule"] for x in [*found, *gone] for w in self.weaker(x["rule"], x.get("file", s), x.get("n", s["n"])) if w["less"]}
        mine = [n for n in yes if n in s["rules"]]
        n_weak = len([n for n in mine if n in weak])
        out.append("| %s | %d / %d%s |" % (t("row_proved"), len(mine), len(s["rules"]), t("proved_weak", n_weak) if n_weak else ""))
        out.append("| %s | %s |" % (t("row_assumed"), ", ".join("`%s`" % a for a in s["assumes"]) or t("none")))
        c = (s.get("mutants") or {}).get("count")
        if c:
            out.append("| %s | %s |" % (t("row_copies"), t("copies", c["noticed"], c["harm"], c["partly"], c["missed"])))
        if self.objections is not None:
            out.append("| %s | %s |" % (t("row_critic"), t("critic", len(self.objections), sum(x["real"] for x in self.objections)) if self.objections else t("none")))
        skip = []
        if s["seen"]["reached"] < s["seen"]["instructions"]:
            skip.append(t("not_code", s["seen"]["instructions"] - s["seen"]["reached"], s["seen"]["instructions"]))
        if self.undescribed():
            skip.append(t("not_ops", ", ".join("`%s`" % x for x in self.undescribed()[:8])))
        if not s["exact"]:
            skip.append(t("not_rest"))
        if s["gaps"]:
            skip.append(t("not_gap", len(s["gaps"])))
        out.append("| %s | %s |" % (t("row_not"), "; ".join(skip + [t("not_always")])))
        if s["assumes"]:
            out += ["", "## " + t("h_assumed"), ""]
            for a, x in s["assumes"].items():
                out.append(t("assumed", a, self.cond(self.f.assumes[a][0]), x["because"], ", ".join("`%s`" % n for n, u in s["under"].items() if a in u)))
                for y in s["findings"]:
                    if y["kind"] == "assumption" and y["rule"] == a:
                        out += [t("without")] + ["  " + l for l in self.run(y["run"])]
        last: list = []
        if found:
            out += ["", "## " + t("h_find"), "", t("either")]
            for x in sorted(found, key=lambda x: not x["by strangers"]):
                out += self.told(x, next(y["n"] for y in self.read if s["said"].get(x["rule"], "") == y["said"].get(x["rule"], "") and any(z["rule"] == x["rule"] for z in y["findings"])), s, last)
        if gone:
            out += ["", "## " + t("h_gone"), "", t("gone_note")]
            for x in gone:
                out += self.told(x, x["n"], x["file"], last)
        out += ["", "## " + t("h_proved"), ""]
        if yes:
            out += [t("proved_note"), "", "- " + t("form")] + ["- %s — %s%s" % ("`%s`" % n if not n.endswith(" : fixed") else "`fixed`", self.rule(n), t("weak_mark", weak[n]) if n in weak else "") for n in yes]
        else:
            out.append(t("none"))
        if no:
            out += ["", "## " + t("h_not"), "", t("not_note") + (" " + t("n_more") if any(x.get("at") for x in no.values()) else ""), ""] + ["- `%s` — %s: %s" % (n, self.rule(n), self.why_not(x)) for n, x in no.items()]
        if c:
            out += ["", "## " + t("h_copies"), "", t("copies_note", c["copies"], c["stops"], c["omits"], c["same"], c["not reached"])]
            for x in s["mutants"]["list"]:
                if x["state"] != "noticed":
                    m = x["miss"]
                    out.append(t("copy", x["instr"], "%s:%d" % ("/".join(map(str, x["path"])) or "root", x["bit"]), self.kind(x["kind"]), x["harmful runs"] - x["noticed runs"], x["harmful runs"], self.who(m["from"]), m["message"],
                                 self.outcome(m["copy"]), self.outcome(m["sound"])))
        by = {}
        for x in s["table"]:
            part, _, fld = x["part"].partition(" ") if x["part"].startswith("field ") else (x["part"], "", "")
            if x["noticed"] < x["runs"] and (part, x["how"]) in FREE:
                said = FREE[part, x["how"]][self.l]
                by.setdefault(said % fld if fld else said, []).append("%s %d/%d (%s)" % (self.op(x["operation"]), x["runs"] - x["noticed"], x["runs"], t("acts" if x["effect"] == "done" else "refuses")))
        if by:
            out += ["", "## " + t("h_free"), "", t("free_note"), ""] + ["- %s: %s" % (k, ", ".join(v[:8]) + (" …" if len(v) > 8 else "")) for k, v in by.items()]
        if self.objections:
            out += ["", "## " + t("h_critic"), "", t("critic_note")]
            for x in sorted(self.objections, key=lambda x: not x["real"]):
                out += ["", "- " + t("obj_real" if x["real"] else "obj_not") + " " + t("obj", x["who loses"], x["why"]), ""]
                out += ["  " + l for y in x["steps"] for l in self.run(y)] if x.get("steps") else ["  > " + l for l in x["run"].split("\n") if not l.startswith("names you")]
                if x["instead"]:
                    i = x["instead"]
                    out.append("  > → " + "; ".join([*("%s %s → `%s`" % (submit.amount(int(o["value"])), "нанотон" if self.l else "nanoTON", o["to"]) for o in i["sends"]), *("`%s` = %s" % (f["field"], f["value"]) for f in i["fields"])]))
        out += self.taken_back()
        out += ["", "## " + t("h_form"), "", "```", s["text"].split("\nrule ")[0].strip()[:3000], "```"]
        out += ["", "## " + t("h_words"), "", t("words_note"), ""]
        end = self.log.get("end")
        if end:
            out.append("- %s: “%s”" % (t("summary"), end["summary"]))
        out += ["- `%s`: “%s”" % (n, x) for n, x in s["notes"].items()] + ["- %s: “%s”" % (t("gap"), g) for g in s["gaps"]]
        docs = {"map": "карта", "standard": "общие вопросы", "data": "данные", "language": "язык", "listing": "листинг", "rules": "правила"}
        read = ", ".join("%s %d %%" % (docs.get(k, k) if self.l else k, 100 * len(v) // max(1, self.log.get("lines", {}).get(k, 1))) for k, v in self.log["read"].items())
        out += ["", t("effort", read or t("none"), self.log.get("tried", 0), len(self.log["submissions"]), len(self.log["submissions"]) - len(self.read))]
        v = self.log.get("version")
        if v:
            names = {"agent": "написанное для агента", "tool": "программы", "proof": "формализация", "built": "собранное"}
            out.append(t("version", ", ".join("%s `%s`" % (names[k] if self.l else k, x) for k, x in v.items())))
        out.append("")
        return "\n".join(out)

    def outcome(self, x: dict) -> str:
        if x.get("effect", "done") != "done":
            return self.t("o_refuses")
        sent = ", ".join("%s → %s" % (submit.amount(o["value"]), self.name(o["to"])) for o in x["sent"][:3])
        return self.w("and").join([self.t("o_sends", sent) if sent else self.t("o_quiet"), self.t("o_changes", submit.said_changed(x["changed"], self.l)) if x["changed"] else self.t("o_still")])

    def op(self, o: str) -> str:
        if self.l == 0:
            return o
        for a, b in (("an empty body", "пустое тело"), ("a body under 32 bits", "тело короче 32 бит"), (", bounced", ", вернулось")):
            o = o.replace(a, b)
        return o

    def at_whose(self, found: list[dict]) -> str:
        """The first line of the page: to whom the money goes, and who else the data name."""
        paid = [self.parties(x["run"]) for x in found if x["run"]["sent"]]
        if not paid:
            return ""
        got = sorted({g for p in paid for g in p[0]})
        rest = sorted({g for p in paid for g in p[1]} - set(got))
        return self.t("find_cost", ", ".join(got), ", ".join(rest)) if rest else self.t("find_cost0", ", ".join(got))

    def taken_back(self) -> list[str]:
        t, now, out, seen = self.t, self.s["said"], [], set()
        for s in self.read[:-1]:
            gate = {x["rule"]: x["gate"] for x in s["refusals"]}
            broken = {x["rule"] for x in s["findings"] if x["kind"] != "assumption"}
            for n in s["said"]:
                text = s["said"].get(n, "")
                if n in broken or (n, text) in seen or n in s["said"] and now.get(n) == text or n.endswith(" : fixed") and n in {x["rule"] for x in self.findings()}:
                    continue
                seen.add((n, text))
                out.append(t("drawn", n, s["n"], "; ".join(filter(None, ["`%s`" % text if text else "", t("drawn_refused", gate[n]) if n in gate else "",
                                                                       t("drawn_now", "`%s`" % now[n]) if n in now else t("drawn_gone")]))))
        return ["", "## " + t("h_drawn"), ""] + out if out else []


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("package", type=Path)
    ap.add_argument("journal", type=Path)
    ap.add_argument("--name", default="Contract")
    ap.add_argument("--author", default="?")
    ap.add_argument("--critic", type=Path, help="the journal of the critic")
    a = ap.parse_args()
    for l, f in ((0, "report.md"), (1, "report.ru.md")):
        p = Page(a.package, a.journal, a.name, a.author, l, a.critic)
        (a.journal / f).write_text(p.text())
    yes, no = p.proved()
    (a.journal / "report.json").write_text(json.dumps({"findings": p.findings(), "proved": yes, "not proved": no, "assumed": p.s["assumes"], "copies": (p.s.get("mutants") or {}).get("count"),
                                                       "seen": p.s["seen"], "undescribed": p.undescribed(), "submissions": len(p.log["submissions"])}, ensure_ascii=False, indent=1))
    print(a.journal / "report.md")
    return 0


if __name__ == "__main__":
    sys.exit(main())

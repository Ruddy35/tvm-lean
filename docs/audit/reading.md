# Аудит: чтение кода модели рядом с C++

Эталон: `ton-blockchain/ton` @ `3d478cb`. Начат 2026-12-23. Каждая функция C++ прочитана рядом с определением
модели: порядок проверок, исключения, газ на каждом раннем выходе, пороги версий, что остаётся в регистрах,
когда исключение уходит обработчику, края чисел, экзотические ячейки, глубина.

Как читать таблицы. **Чтением** — функция прочитана целиком рядом с моделью. **Входом** — какие случаи её
исполняют: О — наборы оракула и fuzz репозитория; Г — генераторы этого аудита (ниже). **Вердикт** —
«совпадает» или номер находки. Совпадение означает: различий при чтении не найдено и ни один вход их не
показал; это не доказательство.

## Находки

| № | Что | Где в C++ | Минимальный вход | Состояние |
|---|---|---|---|---|
| 1 | Исключение в цепочке прыжков к обработчику `c2`, начатой самим `run_inner`, завершает VM («exception while handling exception»); модель обрабатывала его снова и снова, до конца газа | vm.cpp:495-501, vm.h:394-399 | `1 2 3 4 INT, CONT:<{ c0 PUSH c2 POP 77 THROW }> 0 3 SETCONTARGS REPEAT`, версия 16: C++ — код 2, газ 320; модель — −14, 10 020. Во всех версиях: `CONT:<{ c0 PUSH c0 POP UNTILEND c0 PUSH c2 POP 77 THROW }> c0 POP UNTILEND c0 PUSH -1 INT SWAP UNTIL`: C++ — код 2, газ 398 | исправлено |
| 2 | До версии 4 списание не проверяет лимит: `gas.check()` в конце шага срабатывает после прыжка, и газ стека замыкания или исключение прыжка входят в расход | vm.cpp:483-485, vm.h:203-209 | `7d7b…f2ff` (в `Gen/Reading`), версия 3, лимит 250: C++ — 306, модель — 256 | исправлено |
| 3 | `THROW*` списывает газ исключения через `consume_gas_chk` и до версии 4 | vm.cpp:389, 399 | `7a71797bed418014ed12ed52f2c04d`, версия 0, лимит 250: C++ — 260, модель — 310 | исправлено |
| 4 | Цены газа `gas_flat_pfx#d1 … gas_prices#dd` не разбираются: второй разбор начинается с начала среза | mc-config.cpp:795-806 | `GETGASFEE` с такой записью в `c7`: C++ — 9, модель — 120 000 | исправлено |
| 5 | Дочерняя VM, у которой газ кончился на оплате бесплатного газа (`RUNVM` с изоляцией), остаётся без библиотек, и родитель их не получает назад (библиотеки — до версии 10, счёт загруженных — всегда) | vm.cpp:733-749, 776-777 | `CHKSIGNU`, `RUNVM 8` (1000 газа) с `RUNVM 128` внутри, `CTOS` библиотеки, версия 9: C++ — 9, модель — 0 | исправлено |
| 6 | `AND`, `OR`, `XOR`: если у операнда под вершиной меньше 52-битных цифр, чем у вершины, а результату нужна ещё одна, C++ теряет его — NaN (`int_ov` без `Q`), во всех версиях | bigint.hpp:938-941 | `-2 -(2^103+1) QXOR`: C++ — NaN, модель — число | исправлено |
| 7 | Кортеж длиннее 255 (только в начальном стеке или `c7`): `INDEX` его отвергает, `QTLEN` — нет | tupleops.cpp:101, 273-279 | `QTLEN` на 256 элементах: C++ — 256, модель — 7 | исправлено |
| 8 | Удаление из словаря строит путь заново: библиотечная ячейка на нём заменяется содержимым библиотеки, и новый корень может быть глубже 1024 — `cell_ov`; модель отдавала такой словарь | dict.cpp:1117-1187, 913-998 (`finish_create_fork`, `CellBuilder::finalize`) | `DICTUDEL` (и `DELGET`, `REMMIN`, `REMMAX`, `SETGETOPTREF` с null, `PFXDICTDEL`) на словаре, у которого под тремя развилками — библиотека глубины 1023: C++ — 8, модель — 0 | исправлено |
| 9 | `SETLIBCODE`, `CHANGELIB`: библиотеку счёта эмулятор не проверяет (`Maybe ^Cell`); у значения со ссылкой, но без бита `public`, C++ читает этот бит единицей, и действие удаётся; модель давала код 42 | transaction.cpp:2383-2394 | `library-value/no-bit/*` (`Tests/Tx/Gen.lean`), версии до 15 | исправлено |
| 10 | Счёта нет (`account_none`): эмулятор заводит его сам и читает `ShardAccount` и счёт через `tlb::unpack`, которому данные после записи не мешают; модель отказывала | emulator-extern.cpp:124-179 | `cov/account/none/*`: `ShardAccount` с лишним битом или ссылкой, `account_none` с битами и ссылкой после тега | исправлено |
| 11 | Такой счёт — не особый (`is_special` ставит только `Account::unpack`), хотя бы конфигурация и называла его адрес (параметр 31, адрес конфигурации): `last_paid` — время, а не 0, лимиты газа и сборы — обычные. Так же в сети: сборщик и проверка блока у отсутствующего счёта зовут `init_new` | emulator-extern.cpp:169-179, transaction.cpp:485, 538-579; collator.cpp:2702-2706, validate-query.cpp:5536-5540 | `cov/account/none-special/*`: перевод, развёртывание, возврат, во всех версиях 0..16 | исправлено |
| 12 | Конфигурация: у параметра 0 проверяется только число бит (ссылки допустимы); параметр 12 с неверным описанием воркчейна — ошибка разбора всей конфигурации; запись параметра 45 с лишними данными — не запись | emulator-extern.cpp:77; mc-config.cpp:502-520, 2211-2274; 2488-2502 | `cov/config/p0-ref`, `cov/config/p12/*` (19 из 51 случая падали), `cov/config/p45-tail` | исправлено |
| 13 | Сумма валюты в сообщении, которую `block::tlb` не берёт (0 или ведущий нулевой байт): с версии 9 `original_balance` недействителен, но фаза идёт дальше, транзакцию отвергает лишь `serialize`; модель останавливалась на «не моделируется». Ноль, который есть в обеих суммах, она к тому же складывала и вычитала, а C++ — нет (`CombineError`): зачисление не удаётся, резерв с режимом 4 аварийно завершает C++ | transaction.cpp:1843-1851, 3187-3197; block-parse.cpp:356-366; tlblib.hpp:216-227 | `abort/reserve-*`, `padded-msg-extra-zero-own`; найдено изменёнными и случайными транзакциями (`--mutate`, `--wide`) | исправлено |
| 14 | Новая ячейка глубже 1024, чьё создание исчерпало газ: с версии 4 `register_cell_create` бросает «газ кончился» раньше, чем `DataCell::create` смотрит на глубину; модель давала `cell_ov` и списывала ещё 50 | CellBuilder.cpp:45-66, 85-98; vm.cpp:687-689 | `oracle/depth/*/gas500`, `gas560`, `gas620`: `ENDC` на ссылке глубины 1024, лимит 500, версия 16: C++ — 554, модель — 604. То же `STBREF*`, `ENDCST`, `HASHSU`, `SENDRAWMSG`, `SETCODE`, `SETLIBCODE`, `CHANGELIB`, `RAWRESERVE*`, `SENDMSG`; найдено составными программами (`--splice`) | исправлено |
| 15 | Внешнее сообщение, у которого тег источника `$10` или `$11`: `tlb::unpack` читает его как `addr_extern$01` (тег не перепроверяет), и счёт, не принявший сообщение, отвечает своим кодом; модель отвергала сообщение сразу. Если счёт сообщение принял, отказывают обе стороны (`serialize`) | transaction.cpp:931-934, `MsgAddressExt::{get_tag, skip}` (block-auto) | `cov/in-msg/ext-src-tag*`; найдено изменёнными транзакциями сети | исправлено |
| 16 | Глобальная версия хранится в `int`: от 2^31 она отрицательна, то есть ниже любого порога; модель считала её наибольшей | mc-config.h:594 | `cov/config/p8-version*`; найдено `--mutate` | исправлено |
| 17 | Ячейка глубже 1024 при сборке ответа: сообщение глубиной 1023 и 1024 (в транзакции оно двумя ячейками ниже), новый счёт глубже 1024, счёт глубиной 1024 в `ShardAccount`: `CellBuilder::finalize` бросает `CellWriteError`, эмулятор аварийно завершается; модель отдавала такую ячейку. В сети таких сообщений нет: они сами лежат в транзакциях | transaction.cpp:3620, 3726, 3764-3772, 3818; emulator-extern.cpp:203-207, 282-286 | `deep/*` (`Tests/Tx/Aborts.lean`), 187 + 153 случая во всех версиях; найдено `--splice-tx` | исправлено: `unsupported` |
| 18 | Замороженный счёт с хэшем словаря хранения (с версии 11) и долгом с балансом вместе от 13 байт не помещается в 1023 бита: `append_cellslice_bool` — ложь, транзакции нет; модель отдавала ячейку из 1065 бит | transaction.cpp:3725 | `cov/state/frozen-due*`; найдено `--wide` | исправлено |
| 19 | `PFXDICTSET`, `PFXDICTADD`, `PFXDICTREPLACE`: развилка, метка которой занимает все `n` бит ключа (словарь построен для ключей длиннее `n`). C++ оставляет словарь как есть и отвечает «ложь»; модель бросает `dict_err`: проверку «битов ключа не осталось» она взяла из `lookup_prefix`, а в `pfx_dict_set` её нет | dict.cpp:793, 868-879 | словарь — развилка с меткой `0110`, `n` = 4, ключ `0110`: C++ — код 0, модель — 10; во всех версиях; `oracle/full-fork*`; найдено `--splice` | исправлено |
| 20 | До версии 4 `load_library` ищет библиотеку с интерфейсом самой VM: узел коллекции — библиотечная ячейка — сам загружается как библиотека, ищется в коллекциях и оплачивается; модель считала библиотеку ненайденной | vm.cpp:657-661, 708-717 | `CTOS` библиотечной ячейки, на пути к которой в коллекции лежит библиотечная ячейка, `oracle/library-node/*`, версии 0-3: C++ — код 0, модель — 9; найдено `--mutate` | исправлено |
| 21 | Параметр 31 испорчен и существующий счёт мастерчейна не распаковывается в сгенерированную запись: C++ отвечает ошибкой раньше, чем смотрит на параметр; модель — «(C++ aborts)». Распаковка записи только пропускает поля: ведущие нули сумм и данные после записи допустимы, любой тег `StorageExtraInfo`, кроме `000`, считается `001` | emulator-extern.cpp:149, 169, 247, 263 | `special31/*` (`Tests/Tx/Aborts.lean`); найдено `--reversion` | исправлено |
| 22 | `capabilities` параметра 8 хранятся в `long long`: от 2^63 они отрицательны, и `has_capabilities` — ложь, то есть нет ни одной; у отскочившего сообщения нет тела (`capBounceMsgBody`); модель смотрела на бит | mc-config.h:595, 617-628, transaction.cpp:4337 | `config/p8-capabilities/*`, все версии; найдено `--mutate` | исправлено |
| 23 | Отскок: `balance -= msg_balance` стоит до записи сбора, и испорченный словарь валют сообщения обрывает C++ раньше, чем сбор от 2^63 не помещается; модель — «bounce phase» | transaction.cpp:3466, 3478-3484 | `abort/bounce-extra`; найдено `--wide` со случайными ценами | исправлено |

Почему их не было в сверке. 1 — ни один генератор не клал `c0` цикла в `c2`. 2 и 3 — версии ниже 4 с лимитом,
который кончается внутри прыгающей инструкции. 4 — запись `dd` внутри `d1` не встречалась ни целиком, ни в
случайных `c7`. 5 — нужны вместе бесплатный газ, вложенный `RUNVM` и библиотека. 6 — fuzz отбрасывал начальные
стеки с числами больше 10^18 (исправлено, см. ниже), а обрезанные края степеней двойки не давали пар нужной длины. 8 — глубина
проверялась у вставок, у удалений её не ждали: без библиотек путь только укорачивается. 9 — словарь библиотек
всегда строился правильным. 10, 11 — все случаи отсутствующего счёта строил один построитель, а особый
адрес брали только у существующих. 12, 16 — конфигурации были правильными. 14 — случаи глубины шли с запасом газа, а развёртка лимитов — только
по собственным случаям наборов. 19 — все случаи префиксных словарей строились для той же длины
ключа, с которой их потом читали: словаря с чужим `n` не было ни у одного набора, хотя контракт может дать любое `n`. Теперь
весь этот класс входов строит `Tests/Harness/Gen/DictShape.lean`: случайные деревья, прочитанные с чужим `n` всеми `DICT*`, `SUBDICT*` и `PFXDICT*`.
20 — библиотечной ячейки внутри самой коллекции не строил ни один набор (`Tests/Harness/Gen/LibraryNodes.lean`). 21 — две порчи сразу. 22 — биты
параметра 8 брали такими, какие бывают в сети.

## Где C++ аварийно завершается

Исключение `vm::VmError`, которое в эмуляторе никто не ловит, или обращение по нулевой ссылке. Ответа C++ нет, и модель не
выдаёт свой за него: она отвечает `unsupported` с причиной и пометкой «(C++ aborts)». Таких входов в сети нет.

| Вход | Где в C++ | В модели |
|---|---|---|
| сообщение, `ShardAccount` или счёт в нём — особая ячейка | emulator-extern.cpp:117, 124, 131 (для tick-tock 236, 243) | `emulate`, `emulateTickTock` |
| тело сообщения в ссылке — особая ячейка | transaction.cpp:1031 | `Tx.unpackInputMsg` |
| конфигурация: словарь испорчен, значение — не ровно одна ссылка, особая ячейка в параметрах, которые читает `load_cell_slice`; параметры 12 и 31 — не ровно `HashmapE` | mc-config.cpp:246-299, 744-850, 2044-2176; dict.cpp:122-154, 341-348, 447-487 | `Config.decodeAborts`, `Config.fetchAborts` (`Transaction/ConfigAborts.lean`) |
| список готовых контрактов (параметр 45) испорчен на пути к коду | mc-config.cpp:2488-2492 | `Tx.computePhaseRun` |
| словарь валют счёта или сообщения испорчен (развилка с лишними данными и т. п.) | dict.cpp:2032-2248 | `DictFail.malformed` |
| резерв с режимом 4 при недействительном `original_balance` (находка 13), с версии 10 | transaction.cpp:3191, 3197 | `Tx.actionReserve` |
| режим 64 без входящего сообщения или с невалидной суммой | transaction.cpp:2951, 2974 | `Tx.actionSendMsg` |
| библиотека счёта без ссылки под хэшем действия | transaction.cpp:2386-2387 | `Tx.changeLibraryAborts` |
| испорченный словарь библиотек счёта мастерчейна, если библиотеки изменились | transaction.cpp:3263-3271 | `Tx.checkStateLimits` = `none` |
| плата за хранение отрицательна, сбор за газ больше баланса (только при ценах от 2^63) | transaction.cpp:826, 2072 | `Tx.storageAborts`, `Tx.payGas` |

## Генераторы

Случайные программы, исполняемые обеими сторонами (`runvmx` релиза v2026.08 и нативная сборка модели), сверяются
код выхода, газ, `c4`/`c5` и стек с содержимым срезов и построителей. Версии 0, 3-6, 8-14, 16.

| Генератор | Что строит |
|---|---|
| `cf` | управление: замыкания с аргументами и захваченным стеком в каждой инструкции, берущей продолжение; продолжения из регистров как значения; перенос `c0`..`c3` в `c2` перед исключением; `TRY`, циклы, `RUNVM` |
| `ar` | арифметика на числах у степеней двойки (границы цифр 52, 104, 156, 208 бит), NaN, края 257 бит |
| `di` | словари с испорченными узлами (метка, развилка, лист, лишние биты и ссылки, неканонические метки), экзотические узлы (библиотека, обрезанная ветвь, доказательство, обновление), библиотеки есть и нет; все инструкции словарей, префиксные тоже |
| `ex` | экзотические ячейки всех видов и масок уровня в инструкциях ячеек, `ENDXC` из их битов, код из них, `c4`/`c5` и действия с ними, глубины 511-513 и 1023-1024 |
| `rv` | `RUNVM` со всеми битами режима в четыре уровня: подписи, загрузки, библиотеки, `COMMIT`, лимиты, ошибки внутри |
| `raw`, `c7` | случайные опкоды с операндами; `c7`, изменённый контрактом, для всех инструкций TON |

Сверки, оставшиеся в репозитории (`docs/development/running-tests.md`):

- `tvm-lean-tests --splice N/S` — программы, составленные из случаев всех наборов: подряд на общем стеке или каждая на своём и под обработчиком
  (`Tests/Harness/Splice.lean`); каждая инструкция исполняется в состоянии, которое оставили другие. Нашла 14;
- `tvm-lean-tx-test --mutate N` — транзакции наборов или сети (`--base`) с одним–тремя случайными изменениями в ячейках счёта, сообщения, кода
  со списками действий, параметров и библиотек (`Tests/Tx/Mutate.lean`). C++ идёт в процессе, который может умереть: тогда и модель обязана
  сказать «(C++ aborts)». Нашла 13, 15, 16, 22 и строгость развилок.
- `tvm-lean-tests --splice-tx N/S` — те же составленные программы как код счёта в случайной транзакции (версия, цены, счёт, сообщение). Нашла 17;
- `tvm-lean-tx-test --wide N` — случайные списки действий в `c5`, сообщения, счета и конфигурации, поле за полем (`Tests/Tx/Wide.lean`). Нашла 18, 23 и ноль
  валюты в 13; цены и пороги параметра 43 — тоже случайные;
- `tvm-lean-tx-test --reversion N --base` — транзакции сети под другой глобальной версией, половина — с изменёнными ячейками. Нашла 21;
- `tvm-lean-tests --shape N/S` — случайные словари, в том числе повреждённые, прочитанные с длиной ключа, для которой они не построены, всеми инструкциями
  словарей; `--digits N/S` — целые у границ 52-битных цифр C++ в инструкциях, берущих числа.

Каких ветвей C++ не берёт ни один вход и почему — `coverage-cpp.md`.

Открыто: коллекция библиотек, корень которой — библиотечная ячейка (или путь к её библиотеке снова ведёт через неё), до версии 4 ищется в
себе самой без конца: у C++ переполняется стек, и процесс умирает. Модель в этом случае отвечает `cell_und` (`libraryResolveLoads`).

## `crypto/vm/vm.cpp`, `vm.h`

| Функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `VmState` (конструкторы), `init_cregs`, `init_cp`, `set_cp`, `force_cp` | да | О | совпадает |
| `convert_code_cell` | да | О (транзакции: код — библиотека, экзотический) | совпадает |
| `call` (две формы), `jump`, `adjust_jump_cont`, `ret`, `ret_alt` | да | О, Г `cf` | 2 |
| `jump_to` (vm.h) | да | О, Г `cf` | 1 |
| `c1_envelope`, `c1_save_set`, `extract_cc` | да | О, Г `cf` | совпадает |
| `throw_exception` (две формы) | да | О, Г `cf` | 1, 3 |
| `step`, `run_inner`, `run` | да | О, Г `cf`, `rv` | 1, 2 |
| `try_commit`, `force_commit` | да | О, Г `ex` | совпадает |
| `load_library`, `lookup_library_in`, `register_cell_load`, `register_cell_load_free` | да | О, Г `di`, `ex` | 20 |
| `run_child_vm`, `restore_parent_vm` | да | О, Г `rv` | 5 |
| `GasLimits` (vm.h) | да | О, Г `rv` | совпадает |
| `run_vm_code`, `register_library_collection`, `get_state_hash` | да | — | вне модели (обёртки) |

## `crypto/vm/continuation.cpp`, `continuation.h`

| Функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `ControlRegs::{get, set, define, ^=, &=}`, `define_c*` | да | О, Г `cf` | совпадает |
| `QuitCont`, `ExcQuitCont`, `PushIntCont`, `ArgContExt`, `RepeatCont`, `AgainCont`, `UntilCont`, `WhileCont`, `OrdCont`: `jump`, `jump_w` | да | О, Г `cf` | 1 (исключение условия в цепочке) |
| `VmState::{repeat, again, until, loop_while}` | да | О, Г `cf` | совпадает |
| `serialize`, `deserialize` всех видов | да | — | вне модели: стек get-методов и печать |

## `crypto/vm/stack.cpp`, `stack.hpp`

| Функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `pop_*`, `pop_*_range`, `pop_maybe_*`, `check_underflow` | да | О (короткие стеки каждого набора), Г `raw` | совпадает |
| `push_int`, `push_int_quiet`, `push_smallint`, `push_bool`, `push_maybe_*` | да | О, Г `ar` | совпадает |
| `tuple_index`, `tuple_extend_index`, `tuple_extend_set_index`, `as_tuple_range` | да | О, Г `c7` | 7 |
| `move_from_stack`, `push_from_stack`, `split_top`, `drop_bottom`, `pop_many` | да | О, Г `cf` | совпадает |
| `dump`, `print_list`, `serialize`, `deserialize` | да | — | вне модели |

## `crypto/vm/contops.cpp`

| Функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `exec_execute`, `exec_callx_args(_p)`, `exec_jmpx(_args)`, `exec_callx_varargs`, `exec_jmpx_varargs` | да | О, Г `cf` | совпадает |
| `exec_ret`, `exec_ret_args`, `exec_ret_alt`, `exec_ret_bool`, `exec_ret_varargs`, `exec_ret_data` | да | О, Г `cf` | 2 (неявный и явный `RET` в цикл) |
| `exec_callcc`, `exec_callcc_args`, `exec_callcc_varargs`, `exec_jmpx_data` | да | О, Г `cf` | совпадает |
| `exec_do_with_ref`, `exec_do_with_cell`, `exec_ifelse_ref`, `exec_ifref_elseref` | да | О, Г `ex` | совпадает |
| `exec_runvm_common`, `exec_runvm`, `exec_runvmx` | да | О, Г `rv` | 5 |
| `exec_if`, `exec_ifnot`, `exec_if_jmp`, `exec_ifnot_jmp`, `exec_ifret(_alt)`, `exec_ifnotret(_alt)`, `exec_if_else` | да | О, Г `cf` | 2 (`IFNOTJMP`) |
| `exec_condsel(_chk)`, `exec_if_bit_jmp(ref)` | да | О | совпадает |
| `exec_repeat(_end)`, `exec_until(_end)`, `exec_while(_end)`, `exec_again(_end)` и формы `BRK` | да | О, Г `cf` | 1, 2 |
| `exec_setcontargs_common`, `exec_return_args_common`, `exec_bless*`, `exec_setnum_varargs` | да | О, Г `cf` | совпадает |
| `exec_push_ctr`, `exec_pop_ctr`, `exec_setcont_ctr*`, `exec_setret_ctr`, `exec_setalt_ctr`, `exec_popsave_ctr`, `exec_save*_ctr`, `exec_samealt` | да | О, Г `cf` | совпадает |
| `exec_compos`, `exec_atexit*`, `exec_setexit_alt`, `exec_thenret*`, `exec_invert`, `exec_booleval` | да | О, Г `cf` | совпадает |
| `exec_calldict*`, `exec_jmpdict`, `exec_preparedict` | да | О | совпадает |
| `exec_throw_fixed`, `exec_throw_arg_fixed`, `exec_throw_any`, `exec_try` | да | О, Г `cf` | 1, 2, 3 |
| `exec_set_cp*` | да | О | совпадает |

## `crypto/vm/tonops.cpp`

| Функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `exec_set_gas_generic`, `exec_accept`, `exec_set_gas_limit`, `exec_gas_consumed`, `exec_commit` | да | О, Г `rv` | совпадает (`stop_on_accept_message` — только сборщик блоков) |
| `get_param`, `get_unpacked_config_tuple`, `exec_get_*param*`, `exec_get_config_dict`, `exec_get_prev_blocks_info` | да | О, Г `c7` | совпадает |
| `exec_get_config_param`, `exec_get_global_id` | да | О | совпадает |
| `exec_get_global*`, `exec_set_global*` | да | О, Г `raw` | совпадает |
| `exec_get_gas_fee(_simple)`, `util::get_gas_prices` | да | О, Г `c7` | 4 |
| `exec_get_storage_fee`, `exec_get_forward_fee(_simple)`, `exec_get_original_fwd_fee`, `exec_get_precompiled_gas` | да | О, Г `c7` | совпадает |
| `exec_get_extra_currency_balance` | да | О | совпадает |
| `generate_randu256`, `exec_randu256`, `exec_rand_int`, `exec_set_rand` | да | О, Г `c7` | совпадает |
| `exec_compute_hash`, `exec_compute_sha256`, `exec_hash_ext` | да | О, Г `ex` | совпадает; `Hasher.cpp` — векторы О |
| `exec_ed25519_check_signature`, `exec_ecrecover`, `exec_secp256k1_*`, `exec_p256_chksign` | да | О | совпадает; сами проверки подписи — векторы О |
| `exec_ristretto255_*` | да | О | совпадает |
| `exec_bls_*`, `bls_calculate_multiexp_gas` | да | О | совпадает |
| `exec_compute_data_size`, `VmStorageStat::add_storage` (boc.cpp) | да | О, Г `ex` | совпадает |
| `exec_load_var_integer`, `exec_store_var_integer`, `util::{load,store}_var_integer_q` | да | О, Г `raw` | совпадает |
| `skip_maybe_anycast`, `skip_message_addr`, `parse_message_addr`, `do_rewrite_addr` и инструкции адресов | да | О, Г `raw` | совпадает |
| `exec_{load,store}_(opt_)std_address` | да | О | совпадает |
| `exec_send_raw_message`, `exec_reserve_raw`, `exec_set_code`, `exec_set_lib_code`, `exec_change_lib` | да | О, Г `ex` | совпадает |
| `exec_send_message`, `parse_addr_workchain` | да | О, Г `c7` | совпадает (находки `model-changes.md`, 1.13) |

## Остальные файлы `crypto/vm`

| Файл, функции | Чтением | Входом | Вердикт |
|---|---|---|---|
| `opctable.cpp`, `dispatch.cpp` | да | все 2^24 опкодов (`audit/README.md`, 2) | совпадает |
| `stackops.cpp` | да | О, Г `raw` | совпадает |
| `tupleops.cpp` | да | О, Г `raw` | 7 |
| `debugops.cpp` | да | О | совпадает |
| `cellops.cpp` | да | О, Г `raw`, `ex` | совпадает |
| `arithops.cpp` | да | О, Г `ar`, `raw` | 6 |
| `common/refint.cpp`, `bigint.hpp`: операции, сдвиги, `mod_div`, `mod_pow2`, `*_fits_bits`, `to_long`, `export_bits`, `import_bits` | да | О, Г `ar` | 6 |
| `dictops.cpp` | да | О, Г `di` | совпадает |
| `dict.cpp`: метки, `lookup`, `dict_set`, `dict_lookup_set`, `pfx_dict_set`, `pfx_dict_lookup_delete` | да | О, Г `di` | совпадает |
| `dict.cpp`: удаление, минимум и максимум, ближайший ключ, поддеревья, `lookup_prefix` | да | О, Г `di` | 8 |
| `cells/CellSlice.cpp`: `load_cell_slice*` | да | О, Г `di`, `ex` | совпадает |
| `cells/CellSlice.cpp`: остальное, `CellBuilder.cpp`, `DataCell.cpp` | да | О, Г `raw`, `ex` | совпадает |
| `bls.cpp` | да | О (векторы) | совпадает |
| `Hasher.cpp`, `ellcurve/p256.cpp`, `ellcurve/secp256k1.cpp` | да | О (векторы) | совпадает; `Ed25519.cpp` — векторы О |
| `dict.cpp`: `dict_combine_with`, `dict_filter`, `check_for_each`, `scan_diff`, `LabelParser::validate_ext`, конструкторы словарей | да | О (транзакции) | развилка обязана иметь ровно метку и две ссылки (в `Transaction/{Config,Extra}.lean` не проверялось) |
| `boc.cpp`: `CellStorageStat`, `VmStorageStat` | да | О | совпадает |

## `crypto/block/transaction.cpp`, `emulator/transaction-emulator.cpp`

Транзакции: О — наборы `tvm-lean-tx-test` (`Tests/Tx`) и случайные транзакции против `libemulator`.

| Функции | Чтением | Вердикт |
|---|---|---|
| `Account::{unpack, unpack_address, unpack_storage_info, unpack_state, compute_my_addr, recompute_tmp_addr, init_new, forget_addr_rewrite_length}` | да | совпадает |
| `StoragePrices::compute_storage_fees`, `prepare_storage_phase`, `prepare_credit_phase` | да | совпадает |
| `unpack_input_msg` | да | совпадает |
| `compute_gas_limits`, `gas_bought_for`, `compute_gas_price`, `prepare_vm_stack`, `prepare_rand_seed`, `prepare_vm_c7`, `prepare_in_msg_params_tuple` | да | совпадает |
| `unpack_msg_state`, `check_in_msg_state_hash`, `compute_vm_libraries`, `prepare_compute_phase` | да | совпадает (готовых реализаций контрактов, `run_precompiled_contract`, у эмулятора нет) |
| `prepare_action_phase`, `try_action_{set_code, change_library, send_msg, reserve_currency}`, `check_replace_src_addr`, `check_rewrite_dest_addr`, `check_state_limits` | да | 9 |
| `prepare_bounce_phase` | да | совпадает |
| `compute_state`, `serialize`, `serialize_*_phase`, `commit` | да | совпадает |
| `account-storage-stat.cpp` целиком | да | совпадает: у одной транзакции эмулятора статистика счёта начинается пустой, и словарь (`get_dict_root`) — словарь её различных ячеек |
| `TransactionEmulator::{emulate_transaction, create_transaction}` | да | совпадает |
| `emulator-extern.cpp`: `decode_config`, `transaction_emulator_emulate_transaction`, `..._emulate_tick_tock_transaction` | да | 10, 11, 12 |
| `mc-config.cpp`: `Config::{unpack, unpack_workchain_list_ext, get_config_param, get_storage_prices, get_gas_limits_prices, get_size_limits_config, get_suspended_addresses, get_burning_config, get_unpacked_config_tuple, get_precompiled_contracts_config, is_special_smartcontract, get_workchain_info}`, `WorkchainInfo`, `PrecompiledContractsConfig`, `fetch_config_params` | да | 12; остальное (`ConfigInfo`, `ShardConfig`, наборы валидаторов) транзакция не читает |
| `block-parse.cpp`: всё, что вызывают `transaction.cpp`, `block.cpp` (`CurrencyCollection`) и эмулятор: `MsgAddressInt`, `MsgAddressExt`, `VarUInteger(Pos)`, `Grams`, `HmLabel`, `Hashmap(E)`, `ExtraCurrencyCollection`, `CommonMsgInfo`, `StateInit`, `Message`, `StorageInfo`, `Account*`, `Tr*Phase`, `TransactionDescr`, `Transaction` | да | 13 |

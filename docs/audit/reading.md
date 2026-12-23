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

Почему их не было в сверке. 1 — ни один генератор не клал `c0` цикла в `c2`. 2 и 3 — версии ниже 4 с лимитом,
который кончается внутри прыгающей инструкции. 4 — запись `dd` внутри `d1` не встречалась ни целиком, ни в
случайных `c7`. 5 — нужны вместе бесплатный газ, вложенный `RUNVM` и библиотека. 6 — fuzz отбрасывал начальные
стеки с числами больше 10^18 (исправлено, см. ниже), а обрезанные края степеней двойки не давали пар нужной длины. 8 — глубина
проверялась у вставок, у удалений её не ждали: без библиотек путь только укорачивается. 9 — словарь библиотек
всегда строился правильным.

Открыто (входы, которых нет в сети; модель отвечает не так, как C++ — по чтению, запуском не проверено):

- `account_none` с лишними битами: `emulator-extern.cpp:120-160` читает `ShardAccount` и счёт без проверки
  конца и создаёт новый счёт; модель отказывает («shard account», «account»);
- значение библиотеки счёта без ссылки (`transaction.cpp:2387`) и испорченный словарь библиотек счёта
  мастерчейна в `check_state_limits` (3263-3271): C++ аварийно завершается, модель даёт код 42 и отказ фазы.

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
| `load_library`, `lookup_library_in`, `register_cell_load`, `register_cell_load_free` | да | О, Г `di`, `ex` | совпадает; библиотека внутри коллекции до версии 4 — открытый пункт `model-changes.md` |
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
| `common/refint.cpp`, `bigint.hpp`: операции, сдвиги, `mod_div`, `mod_pow2`, `*_fits_bits`, `to_long` | да, кроме `export_bits`/`import_bits` | О, Г `ar` | 6 |
| `dictops.cpp` | да | О, Г `di` | совпадает |
| `dict.cpp`: метки, `lookup`, `dict_set`, `dict_lookup_set`, `pfx_dict_set`, `pfx_dict_lookup_delete` | да | О, Г `di` | совпадает |
| `dict.cpp`: удаление, минимум и максимум, ближайший ключ, поддеревья, `lookup_prefix` | да | О, Г `di` | 8 |
| `cells/CellSlice.cpp`: `load_cell_slice*` | да | О, Г `di`, `ex` | совпадает |
| `cells/CellSlice.cpp`: остальное, `CellBuilder.cpp`, `DataCell.cpp` | да | О, Г `raw`, `ex` | совпадает |
| `bls.cpp` | да | О (векторы) | совпадает |
| `Hasher.cpp`, `Ed25519.cpp`, `secp256k1.cpp` | нет | О (векторы) | — |

## `crypto/block/transaction.cpp`, `emulator/transaction-emulator.cpp`

Транзакции: О — наборы `tvm-lean-tx-test` (`Tests/Tx`) и случайные транзакции против `libemulator`.

| Функции | Чтением | Вердикт |
|---|---|---|
| `Account::{unpack, unpack_address, unpack_storage_info, unpack_state, compute_my_addr, recompute_tmp_addr, init_new, forget_addr_rewrite_length}` | да | совпадает; открыто — `account_none` с лишними битами (`emulator-extern.cpp`) |
| `StoragePrices::compute_storage_fees`, `prepare_storage_phase`, `prepare_credit_phase` | да | совпадает |
| `unpack_input_msg` | да | совпадает |
| `compute_gas_limits`, `gas_bought_for`, `compute_gas_price`, `prepare_vm_stack`, `prepare_rand_seed`, `prepare_vm_c7`, `prepare_in_msg_params_tuple` | да | совпадает |
| `unpack_msg_state`, `check_in_msg_state_hash`, `compute_vm_libraries`, `prepare_compute_phase` | да | совпадает (готовых реализаций контрактов, `run_precompiled_contract`, у эмулятора нет) |
| `prepare_action_phase`, `try_action_{set_code, change_library, send_msg, reserve_currency}`, `check_replace_src_addr`, `check_rewrite_dest_addr`, `check_state_limits` | да | 9 |
| `prepare_bounce_phase` | да | совпадает |
| `compute_state`, `serialize`, `serialize_*_phase`, `commit` | да | совпадает |
| `AccountStorageStat::{replace_roots, add_cell, remove_cell, finalize_entry}` (`account-storage-stat.cpp`) | да, кроме словаря (`get_dict_root`) | совпадает: у одной транзакции эмулятора статистика счёта начинается пустой |
| `TransactionEmulator::{emulate_transaction, create_transaction}` | да | совпадает |

## Ещё не читано

`mc-config.cpp` (кроме цен газа, пересылки, хранения и пределов размера), `block-parse.cpp`; их ветви исполняют наборы транзакций (`docs/coverage`).

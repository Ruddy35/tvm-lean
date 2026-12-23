# Код, который исполняет сеть, и инструменты на нём

Цель проекта — любой контракт из одного байткода, поэтому мерой служат не примеры, а то, что исполняет сеть. Здесь: какие коды
это, что с ними делают `tools/contract-map` и `tools/contract-check --standard` сегодня и что их останавливает, взвешенное по настоящим
транзакциям. Инструмент — `tools/corpus` (`tools/README.md`).

## Откуда числа

- **Счёт.** Каждая из 1 988 875 919 транзакций mainnet за 2025-01-01 … 2026-12-22 (721 день, оба воркчейна) по хэшу кода счёта, из открытого
  набора AWS Public Blockchain Data (`usage.py`). VM запускалась в 1 839 562 446; доля ниже — от них. Хэш кода источник называет только
  у последней транзакции счёта в блоке; остальным дан код, который у того же счёта в тот же день. Без кода остались 728 640
  (0,04 %).
- **Коды.** Разных 1 073 904, но использование сосредоточено: 10 кодов — 74 %, 100 — 93,6 %, 200 — 96,1 %. Эти 200 и есть корпус
  (`tools/corpus/corpus.jsonl`): BOC кода (хэш сверен), до трёх настоящих счетов с данными (у 34 кодов меньше трёх), нужные библиотеки. У 10 кодов живых счетов уже нет: взято
  состояние на последний день, когда код видели (поле `then`).
- **Библиотеки.** У 23 кодов из 200 (16,6 % запусков) ячейка кода — ссылка на библиотеку; инструментам дан код, на который она указывает.
- **Имена** — интерфейсы и подписи `tonapi.io`; это подсказка, а не проверенный факт.
- **Размер.** Во всех 200 кодах 229 907 инструкций, медиана 592, наибольший 12 005. По запускам: до 300 инструкций — 8,9 %, до 600 — 66,5 %, до 2 000 — 82,3 %.
- **Версия.** Все счета сети исполняются по одной глобальной версии, сейчас это 18; карта доказывается для всех версий от 4.

## Статически

`contract-check --precheck` по всем 200 кодам: для каждой инструкции и каждого приёма управления, который в них встречается, правило символьного
исполнения есть. Это взгляд на код без исполнения: `CALLDICT` кода 69 он считает разобранным, а карта на нём останавливается.

## Карта

По задаче на код и вид запуска (`ext`, `int` — сообщения, `tt` — tick-tock) при версии от 4, один поток, 6 ГБ, общие загруженные серверы: время
ориентировочное. Виды, которых у кода меньше 2 % запусков, не прогонялись; «-» — это они и те, до которых очередь не дошла. «Complete» — карта с
теоремой полноты и без неразобранных мест. Проценты ниже — от запусков VM, за которыми стоят эти 200 кодов.

| Прогон 2026-12-23 | Карты без пробелов | Частичные, с теоремой | Ничего не осталось | Не прогонялось |
|---|---:|---:|---:|---:|
| `985072d`, 600 с (коды 1–4: 2 700 с), 90 задач | 14,0 % | 0,6 % | 81,3 % | 4,2 % |
| `60206c4` (предел `--seconds`), 900 с, первые 25 задач | — | 21 из 25 | 4 из 25 | очередь идёт |

Второй прогон берёт только то, что в первом не вышло полным. Таблицы ниже — последний результат каждой задачи: коды 1–23 в основном по `60206c4`, остальные по
`985072d`. Полных карт он пока не прибавил; прибавил 19 частичных там, где раньше не оставалось ничего, и поэтому стало видно, что стоит за временем:

- **Время.** Две трети запусков — коды до 600 инструкций, а за 10 минут карта проходит 31–393 разные инструкции (медиана 152 по 23 прогонам). Доля увиденного — мера продвижения, а
  не доказанного.
- **«the end of the run is not a halt»**, почти всегда на операции со словарём (`DICTADDB`, `DICTUADDB`, `DICTUSETREF`, удаление, …), один раз на `CTOS`.
  Такое место есть у кодов 1, 2, 3, 4, 8, 16 и 18 — за этими видами запусков 38,7 %, в том числе wallet v4r2, highload v3 и `int` wallet v5r1. Это
  первая причина после времени.
- **Карта теряется целиком**: `maximum recursion depth` (маршрутизатор и пул ston.fi v2, коды 9 и 14), `(kernel) deep recursion detected` (NFT, коды 7 и 15),
  `the registers are not written out` (коды 33, 36, 37, старый прогон). Причины не искались.
- **`XCHG_0` у кодов 19 и 20** — «cannot run, or not within `check.stepHeartbeats`»; в других кодах та же инструкция проходит, так что это, видимо, слишком долгий шаг.
- **Код из данных**: walletTg (17) исполняет продолжение из данных счёта (`JMPX`): без `--data` дальше идти некуда.

<!-- tools/corpus/run.py report -->

200 codes, 96.1 % of the runs of the VM in 721 days (2025-01-01 to 2026-12-22); of these runs:

| State | Codes and kinds | Share of the runs of these codes |
|---|---:|---:|
| complete | 12 | 14.0 % |
| partial | 22 | 67.9 % |
| time | 49 | 7.1 % |
| failed | 7 | 6.9 % |
| not run | 176 | 4.2 % |

| Cause | Stands in the way of, % of the runs | Part, % | Codes | Ranks |
|---|---:|---:|---:|---|
| time (the places open when it ended) | 64.65 | 58.00 | 16 | 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 16, 18 |
| DictExtInstr.del: the end of the run is not a halt | 19.84 | 3.68 | 3 | 2, 8, 18 |
| DICTUADDB: the end of the run is not a halt | 10.23 | 0.79 | 1 | 1 |
| DICTADDB: the end of the run is not a halt | 7.85 | 1.57 | 1 | 2 |
| time: less than a tenth of the code seen | 3.90 | 3.90 | 21 | 22, 25, 26, 27, 29, 30, 31, 35, 40, 41, 42, 43 |
| DictExtInstr.mutGet: the end of the run is not a halt | 3.81 | 0.17 | 1 | 4 |
| failed: maximum recursion depth has been reached (at AND) | 3.45 | 3.45 | 2 | 9, 14 |
| CTOS: the end of the run is not a halt | 3.07 | 0.13 | 1 | 3 |
| DICTUSETREF: the end of the run is not a halt | 3.07 | 0.13 | 1 | 3 |
| failed: (kernel) deep recursion detected (at BALANCE) | 2.53 | 2.53 | 2 | 7, 15 |
| time: a tenth to a third of the code seen | 2.10 | 2.10 | 17 | 24, 34, 38, 39, 46, 47, 50, 51, 52, 53, 54, 55 |
| XCHG_0: an instruction the exploration cannot run, or not within `check.stepHeartbeats` | 1.08 | 0.14 | 2 | 19, 20 |
| time: a third to two thirds of the code seen | 0.79 | 0.79 | 5 | 28, 32, 58, 59, 61 |
| JMPX: an instruction the exploration cannot run, or not within `check.stepHeartbeats` | 0.60 | 0.60 | 1 | 17 |
| failed: contract_map: the registers are not written out (at SETGLOB) | 0.40 | 0.40 | 2 | 36, 37 |
| DICTUSETB: the end of the run is not a halt | 0.25 | 0.04 | 1 | 16 |
| failed: contract_map: the registers are not written out (at (unknown)) | 0.23 | 0.23 | 1 | 33 |
| time: more than two thirds of the code seen | 0.05 | 0.05 | 1 | 69 |
| CALLDICT: an instruction the exploration cannot run, or not within `check.stepHeartbeats` | 0.01 | 0.01 | 1 | 69 |

| # | Code | Known as | Instructions | Share, % | External | Internal | Tick-tock |
|---:|---|---|---:|---:|---|---|---|
| 1 | `20834b7b72b1` | wallet_v5r1 | 320 | 17.72 | 18 paths, 16 places left (16 by time), 612 s | 6 paths, 13 places left (12 by time), 620 s |  |
| 2 | `feb5ff6820e2` | wallet_v4r2 | 376 | 16.03 | 63 paths, 10 places left (7 by time), 620 s | 36 paths, 16 places left (12 by time), 625 s |  |
| 3 | `11acad795584` | wallet_highload_v3r1 | 306 | 9.99 | 48 paths, 23 places left (21 by time), 683 s | **7** paths, 224 s |  |
| 4 | `6217f872c99f` | elector | 2159 | 7.66 |  | 63 paths, 5 places left (5 by time), 655 s | 10 paths, 22 places left (21 by time), 594 s |
| 5 | `89468f02c78e` | jetton_wallet_governed (library) | 571 | 7.41 |  | 2 paths, 21 places left (21 by time), 774 s |  |
| 6 | `84dafa449f98` | wallet_v3r2 | 69 | 4.04 | **1** paths, 193 s | **1** paths, 7 s |  |
| 7 | `a7a2616a4d63` | nft_item | 1357 | 3.43 | 4 paths, 15 places left (15 by time), 622 s | failed: 393 of the instructions seen |  |
| 8 | `c4844c82c822` | Config Contract | 1288 | 3.24 |  | - | 34 paths, 23 places left (18 by time), 594 s |
| 9 | `a7e2f92c4bcc` | stonfi_router_v2 (library) | 3305 | 2.28 |  | failed: 71 of the instructions seen |  |
| 10 | `beb0683ebeb8` | jetton_wallet_v1 | 439 | 2.11 |  | 23 paths, 13 places left (13 by time), 629 s |  |
| 11 | `8d28ea421b77` | jetton_wallet_v2 (library) | 521 | 1.80 |  | 2 paths, 47 places left (47 by time), 625 s |  |
| 12 | `b61041a58a79` | wallet_v3r1 | 60 | 1.64 | **1** paths, 284 s | **1** paths, 12 s |  |
| 13 | `ed91066ad36e` | jetton_wallet (library) | 890 | 1.20 |  | 0 paths, 26 places left (26 by time), 723 s |  |
| 14 | `ec614ea4aaea` | jetton_master (library) | 3686 | 1.17 |  | failed: 72 of the instructions seen |  |
| 15 | `8b711e680967` | nft_item (library) | 1215 | 0.66 | - | failed: 254 of the instructions seen |  |
| 16 | `203dd4f358ad` | wallet_highload_v2r2 | 128 | 0.62 | 11 paths, 14 places left (12 by time), 566 s | **1** paths, 8 s |  |
| 17 | `9149ae51c1e4` | walletTg | 16 | 0.60 | 0 paths, 1 places left, 9 s | 1 paths, 1 places left, 19 s |  |
| 18 | `64a43970f200` | Config Contract | 1294 | 0.57 |  | - | 34 paths, 20 places left (15 by time), 593 s |
| 19 | `276f7c205893` | stonfi_router | 1245 | 0.57 |  | 1 paths, 15 places left (12 by time), 721 s |  |
| 20 | `a30f0486b813` | dedust_vault | 1749 | 0.51 |  | 0 paths, 20 places left (19 by time), 621 s |  |
| 21 | `226830546dc9` | jetton_wallet | 745 | 0.49 |  | 3 paths, 34 places left (34 by time), 611 s |  |
| 22 | `e2ade46f07c5` | stonfi_vault_v2 (library) | 650 | 0.48 |  | 601 s: 11 of the instructions seen |  |
| 23 | `3b4fbadae83b` | dedust_vault | 954 | 0.47 |  | 1 paths, 50 places left (50 by time), 638 s |  |
| 24 | `9494d1cc8edf` | wallet_highload_v2 | 125 | 0.38 | 601 s: 25 of the instructions seen | **1** paths, 89 s |  |
| 25 | `5b092991650f` | nft_item | 1172 | 0.35 | 601 s: 13 of the instructions seen | 601 s: 13 of the instructions seen |  |
| 26 | `1275095b6da3` | dedust_pool | 2621 | 0.34 |  | 600 s: 48 of the instructions seen |  |
| 27 | `8b65670dcd47` | stonfi_router_v2 (library) | 3305 | 0.29 |  | 601 s: 53 of the instructions seen |  |
| 28 | `8836d2f41b39` | jetton_wallet | 256 | 0.28 |  | 600 s: 90 of the instructions seen |  |
| 29 | `82566ad72b65` | jetton_master | 2279 | 0.26 |  | 601 s: 5 of the instructions seen |  |
| 30 | `778f0d3fe648` | dedust_pool | 2693 | 0.26 |  | 601 s: 48 of the instructions seen |  |
| 31 | `20f694f83803` | jetton_wallet | 1332 | 0.24 |  | 601 s: 87 of the instructions seen |  |
| 32 | `a760d629d534` | jetton_wallet | 443 | 0.24 |  | 601 s: 169 of the instructions seen |  |
| 33 | `d3d14da9a627` | multisig_v2 | 661 | 0.23 |  | failed: 93 of the instructions seen |  |
| 34 | `9db2219b2f2a` | jetton_wallet | 735 | 0.23 |  | 601 s: 152 of the instructions seen |  |
| 35 | `875fac5e08e5` | dedust_vault | 1198 | 0.22 |  | 601 s: 108 of the instructions seen |  |
| 36 | `38e11527f19f` | editable | 836 | 0.20 |  | failed: 57 of the instructions seen |  |
| 37 | `0196d7fcc720` | jetton_master | 1961 | 0.20 |  | failed: 44 of the instructions seen |  |
| 38 | `d3825ce0109e` | jetton_wallet | 454 | 0.18 |  | 600 s: 101 of the instructions seen |  |
| 39 | `6b95a6418b9c` | nft_sale_getgems_v4 | 700 | 0.16 |  | 600 s: 174 of the instructions seen |  |
| 40 | `a0d7cf47c3df` |  | 3744 | 0.16 |  | 600 s: 66 of the instructions seen |  |
| 41 | `2caa61535342` | stonfi_router_v2 (library) | 3305 | 0.16 |  | 601 s: 70 of the instructions seen |  |
| 42 | `5851780d2386` | dedust_v2_cpmm (library) | 5024 | 0.15 |  | 601 s: 45 of the instructions seen |  |
| 43 | `18c7ed8bf5d6` | storm_position_manager (library) | 2163 | 0.15 |  | 600 s: 60 of the instructions seen |  |
| 44 | `42c6cb85fc03` |  | 1612 | 0.14 | 600 s: 150 of the instructions seen | 600 s: 127 of the instructions seen |  |
| 45 | `0679c28b77b8` | stonfi_router_v2 (library) | 2891 | 0.14 |  | 601 s: 72 of the instructions seen |  |
| 46 | `1bfc588273d9` |  | 527 | 0.13 | **24** paths, 179 s | 601 s: 150 of the instructions seen |  |
| 47 | `30dcd7d5b6fc` | nft_item (library) | 1173 | 0.13 | 600 s: 165 of the instructions seen | 600 s: 135 of the instructions seen |  |
| 48 | `45ebbce9b5d2` | wallet_preprocessed_v2 | 36 | 0.13 | **1** paths, 72 s | **1** paths, 5 s |  |
| 49 | `f3b93b1d262f` |  | 1928 | 0.13 | 600 s: 119 of the instructions seen | 601 s: 79 of the instructions seen |  |
| 50 | `7bfa53bce90c` | jetton_wallet | 378 | 0.13 |  | 600 s: 99 of the instructions seen |  |
| 51 | `e2da88070dcf` | jetton_wallet (library) | 634 | 0.12 |  | 600 s: 98 of the instructions seen |  |
| 52 | `a691f2556d1b` |  | 1051 | 0.12 | - | 601 s: 152 of the instructions seen |  |
| 53 | `4adf48135cb5` | jetton_wallet | 437 | 0.12 |  | 600 s: 121 of the instructions seen |  |
| 54 | `a46ef8746f4e` | jetton_wallet | 656 | 0.12 |  | 601 s: 115 of the instructions seen |  |
| 55 | `6a62c0faac43` |  | 615 | 0.11 |  | 600 s: 153 of the instructions seen |  |
| 56 | `24221fa571e5` | nft_sale_getgems_v3 | 529 | 0.11 |  | 600 s: 149 of the instructions seen |  |
| 57 | `431e1485b326` | jetton_wallet (library) | 722 | 0.10 |  | 600 s: 79 of the instructions seen |  |
| 58 | `88410c220f82` | nft_collection | 377 | 0.10 | - | 600 s: 146 of the instructions seen |  |
| 59 | `69226e8b27e8` |  | 472 | 0.09 |  | 601 s: 169 of the instructions seen |  |
| 60 | `12bebb0dc8e2` | jetton_wallet | 947 | 0.08 |  | 600 s: 71 of the instructions seen |  |
| 61 | `893804d36a05` |  | 442 | 0.08 |  | 601 s: 168 of the instructions seen |  |
| 62 | `ea43b3184cb9` |  | 1783 | 0.08 |  | 601 s: 116 of the instructions seen |  |
| 63 | `b54b328c5a71` |  | 3620 | 0.08 |  | 601 s: 35 of the instructions seen |  |
| 64 | `a0f8e9982f78` |  | 1628 | 0.08 | 600 s: 104 of the instructions seen | 600 s: 109 of the instructions seen |  |
| 65 | `f0449dca7dd5` |  | 699 | 0.07 | - | 601 s: 126 of the instructions seen |  |
| 66 | `7602922348e1` | jetton_wallet (library) | 533 | 0.07 |  | 601 s: 154 of the instructions seen |  |
| 67 | `587cc789eff1` | wallet_v1r3 | 57 | 0.07 | **2** paths, 202 s | **1** paths, 14 s |  |
| 68 | `cf5d0b99fa70` | jetton_master (library) | 3660 | 0.07 |  | 600 s: 49 of the instructions seen |  |
| 69 | `454c69574736` |  | 192 | 0.07 | 2 paths, 1 places left, 46 s | 600 s: 165 of the instructions seen |  |
| 70 | `c0f9d14fbc8e` | dedust_pool | 2696 | 0.06 |  | 600 s: 57 of the instructions seen |  |
| 71 | `f24d18f018f6` |  | 322 | 0.06 |  | 601 s: 97 of the instructions seen |  |
| 72 | `fc8df8be21d8` | omniston_referral | 2249 | 0.06 |  | - |  |
| 73 | `4c9123828682` | nft_item_simple | 254 | 0.06 |  | - |  |
| 74 | `a059f23181ab` |  | 292 | 0.06 | - | - |  |
| 75 | `b4a43a9e0c5c` | nft_collection | 459 | 0.06 |  | - |  |
| 76 | `585913bfeb38` | editable | 451 | 0.06 |  | - |  |
| 77 | `9b9891eaa7db` | tonco_router | 1640 | 0.05 |  | - |  |
| 78 | `5f47950a564b` |  | 311 | 0.05 | - | - |  |
| 79 | `32a73767c1f5` | Getgems Deployer | 176 | 0.05 |  | - |  |
| 80 | `05d2746af18c` |  | 1273 | 0.05 | - | - |  |
| 81 | `255fbc8d0830` |  | 492 | 0.05 |  | - |  |
| 82 | `f5824572de82` |  | 288 | 0.05 |  | - |  |
| 83 | `b484529ae4e2` | omniston_referral_vault | 323 | 0.05 |  | - |  |
| 84 | `7a48f05ceef4` | cocoon_wallet | 303 | 0.05 | - | - |  |
| 85 | `bc0ce4cd8ec3` |  | 881 | 0.05 |  | - |  |
| 86 | `d4b299082778` |  | 123 | 0.05 |  | - |  |
| 87 | `595b5a2f13b7` | jetton_wallet | 667 | 0.05 |  | - |  |
| 88 | `4c5c7db2619b` |  | 724 | 0.05 |  | - |  |
| 89 | `8b5ffc9ebfd3` | editable | 901 | 0.05 |  | - |  |
| 90 | `3f79c29d69f3` | nft_item | 483 | 0.05 |  | - |  |
| 91 | `a901e4e8f87c` | jetton_wallet | 107 | 0.04 |  | - |  |
| 92 | `62a0ad6eca13` |  | 118 | 0.04 |  | - |  |
| 93 | `251d1b369bb4` |  | 252 | 0.04 | - | - |  |
| 94 | `8ab52b0b9fe4` |  | 347 | 0.04 | - | - |  |
| 95 | `7f44beadf491` |  | 1882 | 0.04 | - | - |  |
| 96 | `7aa1b7be6804` | jetton_wallet | 552 | 0.04 |  | - |  |
| 97 | `79e1b30be810` | jetton_wallet (library) | 757 | 0.04 |  | - |  |
| 98 | `385a5f0ddb84` |  | 485 | 0.04 |  | - |  |
| 99 | `48629075cfcf` | editable | 449 | 0.04 |  | - |  |
| 100 | `77194588ec1d` | nft_item | 255 | 0.04 |  | - |  |
| 101 | `37e7867c1cfb` |  | 4648 | 0.04 | - | - |  |
| 102 | `aa2c94e71a87` |  | 12005 | 0.04 |  | - |  |
| 103 | `b1d357548b57` | omniston_referral | 2428 | 0.04 |  | - |  |
| 104 | `dec2e3a6bfbb` |  | 1565 | 0.04 |  | - |  |
| 105 | `7b8f0e7f8185` |  | 4105 | 0.04 |  | - |  |
| 106 | `a5c92f6ef36b` |  | 625 | 0.04 |  | - |  |
| 107 | `10e8de1ab0e9` | jetton_wallet (library) | 500 | 0.04 |  | - |  |
| 108 | `f3d7ca53493d` | wallet_v5_beta (library) | 310 | 0.04 | - | - |  |
| 109 | `12011cf2e66c` |  | 423 | 0.03 | - | - |  |
| 110 | `bc947d16346c` | tonco_pool | 3403 | 0.03 |  | - |  |
| 111 | `533695fd5bdb` |  | 221 | 0.03 |  | - |  |
| 112 | `247464ecfe88` |  | 1171 | 0.03 |  | - |  |
| 113 | `f4ba4ebd2678` | jetton_master (library) | 2261 | 0.03 |  | - |  |
| 114 | `23c541bdd0ba` |  | 792 | 0.03 |  | - |  |
| 115 | `4bc09008a9ee` |  | 3389 | 0.03 | - | - |  |
| 116 | `fda348fb56e6` | jetton_wallet | 592 | 0.03 |  | - |  |
| 117 | `c6f40e0fd8c2` |  | 189 | 0.03 | - | - |  |
| 118 | `192535677eed` | tonstake_pool | 2490 | 0.03 |  | - |  |
| 119 | `93b438a335ee` | jetton_master | 1324 | 0.03 |  | - |  |
| 120 | `b784d77f7e04` | hashtag-on-tele.ton | 178 | 0.03 |  | - |  |
| 121 | `4d4eb9bfa2b2` | nft_collection | 417 | 0.03 |  | - |  |
| 122 | `9a3ec14bc098` | tv_pool | 1338 | 0.03 | - | - |  |
| 123 | `0752e4a7887c` |  | 1041 | 0.03 |  | - |  |
| 124 | `64bb2d4661b5` | nft_collection | 313 | 0.03 |  | - |  |
| 125 | `286721003d67` |  | 7446 | 0.03 |  | - |  |
| 126 | `3bcf9ec14a43` |  | 470 | 0.03 | - | - |  |
| 127 | `3764bdad8fc8` | nft_collection | 375 | 0.03 |  | - |  |
| 128 | `cc0d39589eb2` | single_nominator_pool | 267 | 0.03 |  | - |  |
| 129 | `d5431baa6820` | nft_item | 256 | 0.03 |  | - |  |
| 130 | `ba2918c8947e` | jetton_wallet | 521 | 0.03 |  | - |  |
| 131 | `889170121b62` | Marketapp Proxy | 257 | 0.03 |  | - |  |
| 132 | `639467dca3db` |  | 128 | 0.03 | - | - |  |
| 133 | `03ddca0fffb0` | jetton_master | 1351 | 0.03 |  | - |  |
| 134 | `6e61044e411f` | jetton_wallet | 506 | 0.03 |  | - |  |
| 135 | `aac01b976783` |  | 1427 | 0.03 |  | - |  |
| 136 | `ef78974aa8ad` |  | 63 | 0.03 | - | - |  |
| 137 | `c16fb5d47aa4` | jetton_wallet | 811 | 0.03 |  | - |  |
| 138 | `41908169d721` | swapmy1.ton | 1238 | 0.03 |  | - |  |
| 139 | `9e7f5534974c` |  | 461 | 0.03 | - | - |  |
| 140 | `02e3a2370ea3` | nft_item | 302 | 0.03 |  | - |  |
| 141 | `4e95290db280` |  | 172 | 0.03 | - | - |  |
| 142 | `481aaa119034` |  | 202 | 0.03 | - | - |  |
| 143 | `7a635736d508` |  | 144 | 0.03 |  | - |  |
| 144 | `3b5acdbe603e` | nft_item | 324 | 0.03 |  | - |  |
| 145 | `8c740e1ed3ed` |  | 2496 | 0.03 | - | - |  |
| 146 | `acbe91d91a74` | nft_item | 108 | 0.03 |  | - |  |
| 147 | `c845917da4a4` |  | 1357 | 0.03 |  | - |  |
| 148 | `2ad0024ccff1` |  | 724 | 0.03 |  | - |  |
| 149 | `4609b587ae70` |  | 4718 | 0.03 | - | - |  |
| 150 | `81d8f58a1b2a` |  | 232 | 0.02 | - | - |  |
| 151 | `dd6744902176` | nft_item | 109 | 0.02 |  | - |  |
| 152 | `a6f473c81980` |  | 1125 | 0.02 | - | - |  |
| 153 | `7e0385a57658` | nft_item | 530 | 0.02 |  | - |  |
| 154 | `21097ae6d15a` | jetton_wallet (library) | 679 | 0.02 |  | - |  |
| 155 | `2cc9ceb6bcd7` |  | 713 | 0.02 |  | - |  |
| 156 | `b4d838364599` |  | 316 | 0.02 |  | - |  |
| 157 | `bb6f62ade0fe` | nft_auction_v1 | 856 | 0.02 | - | - |  |
| 158 | `12f20aa0b31f` | nft_item | 303 | 0.02 |  | - |  |
| 159 | `43d44716d326` |  | 695 | 0.02 | - | - |  |
| 160 | `6802cf456691` |  | 243 | 0.02 | - | - |  |
| 161 | `9bedc32c0836` |  | 544 | 0.02 |  | - |  |
| 162 | `d2ff3760aead` |  | 99 | 0.02 | - | - |  |
| 163 | `0141a12bb817` |  | 470 | 0.02 |  | - |  |
| 164 | `46315670b400` | jetton_wallet | 552 | 0.02 |  | - |  |
| 165 | `3997a5c1ee89` | dedust_v2_cpmm (library) | 5019 | 0.02 |  | - |  |
| 166 | `6e5d667fa6ef` | nft_offer_getgems_v1 | 698 | 0.02 | - | - |  |
| 167 | `9e06ca30e508` | jetton_wallet | 517 | 0.02 |  | - |  |
| 168 | `24e31b591169` |  | 1442 | 0.02 | - | - |  |
| 169 | `e343e4dc1a3b` |  | 2249 | 0.02 |  | - |  |
| 170 | `cb22eeae5b1f` | editable | 503 | 0.02 |  | - |  |
| 171 | `c924d1f1a124` |  | 677 | 0.02 | - | - |  |
| 172 | `028422d11e89` |  | 235 | 0.02 | - | - |  |
| 173 | `bde65fa991da` |  | 303 | 0.02 | - | - |  |
| 174 | `b078d2448704` |  | 3012 | 0.02 |  | - |  |
| 175 | `4384ca83ef6b` |  | 407 | 0.02 |  | - |  |
| 176 | `81803ad7836f` |  | 1401 | 0.02 | - | - |  |
| 177 | `ba4d975d2b66` | nft_item | 257 | 0.02 |  | - |  |
| 178 | `45a647b2b920` | nft_item | 303 | 0.02 |  | - |  |
| 179 | `98e254dcab8c` |  | 5282 | 0.02 | - | - |  |
| 180 | `d54ebb374b93` |  | 300 | 0.02 |  | - |  |
| 181 | `132b839ce98d` |  | 1817 | 0.02 | - | - |  |
| 182 | `ab7fac60dbbb` | Marketapp Deployer | 170 | 0.02 |  | - |  |
| 183 | `0e8455120d69` |  | 4181 | 0.02 | - | - |  |
| 184 | `5fbbd65fd239` |  | 3014 | 0.02 | - | - |  |
| 185 | `b360d6da4bb8` |  | 925 | 0.02 |  | - |  |
| 186 | `a8596f9f2099` |  | 518 | 0.02 | - | - |  |
| 187 | `492a2a4afcf0` |  | 2046 | 0.02 |  | - |  |
| 188 | `3d2eda1c46ce` |  | 81 | 0.02 |  | - |  |
| 189 | `caec5587c012` | split-fee.ton | 151 | 0.02 |  | - |  |
| 190 | `a7c2e6591f82` |  | 21 | 0.02 |  | - |  |
| 191 | `e92234d14b8f` | Marketapp | 152 | 0.02 |  | - |  |
| 192 | `d7b23e45571c` | jetton_wallet | 1681 | 0.02 |  | - |  |
| 193 | `019e60a4122a` |  | 171 | 0.02 | - | - |  |
| 194 | `473d2f03b6b9` |  | 283 | 0.02 |  | - |  |
| 195 | `73d255a3c1d9` | jetton_wallet | 437 | 0.02 |  | - |  |
| 196 | `009febde3c95` |  | 173 | 0.02 |  | - |  |
| 197 | `2ffbf52beaf8` | nft_item | 441 | 0.02 |  | - |  |
| 198 | `f63cd372823e` | storm_vault | 3182 | 0.02 |  | - |  |
| 199 | `11d87a12d1c0` |  | 1720 | 0.02 | - | - |  |
| 200 | `6a0c0220d907` |  | 359 | 0.02 | - | - |  |

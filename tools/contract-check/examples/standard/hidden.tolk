// Dangerous operations behind places the engine cannot follow: code that comes with the message, a loop whose stack grows,
// a function that calls itself. `contract-check --standard` must let go of the runs there and name each such operation in
// every list; what is behind the check of the owner stays the owner's.
struct Storage {
    owner: address
    price: coins
}

struct (0x20000001) SetOwner { owner: address }
struct (0x20000002) Run { code: cell }
struct (0x20000003) Grow { turns: uint8  newCode: cell }
struct (0x20000004) Deep { turns: uint8  to: address }
struct (0x20000005) OwnerGrow { turns: uint8  to: address }
struct (0x20000006) Note {}

type Msg = SetOwner | Run | Grow | Deep | OwnerGrow | Note

fun runGiven(code: cell): void
    asm "CTOS" "BLESS" "EXECUTE"

fun growing(turns: int): void
    asm "DEPTH DEC 10 SETGLOB" "WHILE:<{ DUP }>DO<{ DEC PUSHNULL SWAP }>" "DROP DEPTH 10 GETGLOB SUB DROPX"

@noinline
fun down(n: int): int {
    if (n <= 0) { return 0; }
    return down(n - 1) + 1;
}

fun payAll(to: address) {
    val out = createMessage({ bounce: false, value: 0, dest: to });
    out.send(128);
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    match (msg) {
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 73;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        Run => { runGiven(msg.code); }
        Grow => {
            growing(msg.turns);
            contract.setCodePostponed(msg.newCode);
        }
        Deep => {
            assert (down(msg.turns) >= 0) throw 74;
            payAll(msg.to);
        }
        OwnerGrow => {
            assert (in.senderAddress == st.owner) throw 73;
            growing(msg.turns);
            payAll(msg.to);
        }
        Note => {}
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

// hidden.tolk with the owner's operations alone: the place the engine cannot follow is behind the check of the owner, so what
// is let go of there is the owner's, and nothing a stranger's.
struct Storage {
    owner: address
    price: coins
}

struct (0x20000001) SetOwner { owner: address }
struct (0x20000005) OwnerGrow { turns: uint8  to: address }
struct (0x20000006) Note {}

type Msg = SetOwner | OwnerGrow | Note

fun growing(turns: int): void
    asm "DEPTH DEC 10 SETGLOB" "WHILE:<{ DUP }>DO<{ DEC PUSHNULL SWAP }>" "DROP DEPTH 10 GETGLOB SUB DROPX"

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
        OwnerGrow => {
            assert (in.senderAddress == st.owner) throw 73;
            growing(msg.turns);
            payAll(msg.to);
        }
        Note => {}
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

// An escrow: lazy storage (only the fields a branch needs are read), a deadline, a state machine. The
// parties, the amount and the deadline never change, a closed escrow stays closed.
struct Storage {
    buyer: address
    seller: address
    amount: coins
    deadline: uint32
    closed: bool
}

struct (0x6e000001) Release {}
struct (0x6e000002) Refund {}

type Msg = Release | Refund

fun pay(to: address) {
    val out = createMessage({ bounce: BounceMode.NoBounce, value: 0, dest: to });
    out.send(SEND_MODE_CARRY_ALL_BALANCE);
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    val msg = lazy Msg.fromSlice(in.body);
    var st = lazy Storage.fromCell(contract.getData());
    match (msg) {
        Release => {
            assert (in.senderAddress == st.buyer) throw 401;
            assert (!st.closed) throw 402;
            st.closed = true;
            contract.setData(st.toCell());
            pay(st.seller);
        }
        Refund => {
            assert (blockchain.now() > st.deadline) throw 403;
            assert (!st.closed) throw 402;
            st.closed = true;
            contract.setData(st.toCell());
            pay(st.buyer);
        }
        else => throw 0xFFFF
    }
}

get fun closed() { return Storage.fromCell(contract.getData()).closed }

// A signed order comes from outside, or in the message of whoever brings it (as in wallet v5), its counter in another place of the body: each works once.
// Its twins: counter-inside.tolk (one that is brought leaves the counter as it is), counter-reset.tolk (anybody may set the counter back).
import "@stdlib/gas-payments"

struct Storage {
    owner: address
    seqno: uint32
    key: uint256
    price: coins
}

struct (0x20000001) SetKey { key: uint256 }
struct (0x20000002) Signed { queryId: uint64  signature: bits512  rest: RemainingBitsAndRefs }

type Msg = SetKey | Signed

struct Order {
    seqno: uint32
    validUntil: uint32
    price: coins
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    match (msg) {
        SetKey => {
            assert (in.senderAddress == st.owner) throw 401;
            st.key = msg.key;
            contract.setData(st.toCell());
        }
        Signed => {
            val req = Order.fromSlice(msg.rest);
            assert (blockchain.now() < req.validUntil) throw 35;
            assert (req.seqno == st.seqno) throw 33;
            assert (isSignatureValid(msg.rest.hash(), msg.signature as slice, st.key)) throw 36;
            st.seqno += 1;
            st.price = req.price;
            contract.setData(st.toCell());
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val signedHash = inMsg.hash();
    val req = Order.fromSlice(inMsg);
    var st = Storage.fromCell(contract.getData());
    assert (blockchain.now() < req.validUntil) throw 35;
    assert (req.seqno == st.seqno) throw 33;
    assert (isSignatureValid(signedHash, signature, st.key)) throw 36;
    acceptExternalMessage();
    st.seqno += 1;
    st.price = req.price;
    contract.setData(st.toCell());
}

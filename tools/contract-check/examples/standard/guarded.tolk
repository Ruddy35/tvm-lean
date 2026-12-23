// A contract of which `contract-check --standard` shows every rule: the owner changes himself, the price and the code, and
// takes money out; a message signed with the key and carrying the counter sets the price; anybody may ask and gets the rest
// of his own message back. Its twin faulty.tolk has the same messages without the checks.
import "@stdlib/gas-payments"

struct Storage {
    owner: address
    seqno: uint32
    key: uint256
    price: coins
}

struct (0x10000001) SetOwner { owner: address }
struct (0x10000002) SetPrice { price: coins }
struct (0x10000003) Pay { amount: coins  to: address }
struct (0x10000004) SetCode { newCode: cell }
struct (0x10000005) Ask {}

type Msg = SetOwner | SetPrice | Pay | SetCode | Ask

struct SignedBody {
    seqno: uint32
    validUntil: uint32
    price: coins
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.fromCell(contract.getData());
    match (msg) {
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 401;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        SetPrice => {
            assert (in.senderAddress == st.owner) throw 401;
            st.price = msg.price;
            contract.setData(st.toCell());
        }
        Pay => {
            assert (in.senderAddress == st.owner) throw 401;
            val out = createMessage({ bounce: false, value: msg.amount, dest: msg.to });
            out.send(SEND_MODE_REGULAR);
        }
        SetCode => {
            assert (in.senderAddress == st.owner) throw 401;
            contract.setCodePostponed(msg.newCode);
        }
        Ask => {
            val out = createMessage({ bounce: false, value: 0, dest: in.senderAddress, body: st.price });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val signedHash = inMsg.hash();
    val req = SignedBody.fromSlice(inMsg);
    var st = Storage.fromCell(contract.getData());
    assert (blockchain.now() < req.validUntil) throw 35;
    assert (req.seqno == st.seqno) throw 33;
    assert (isSignatureValid(signedHash, signature, st.key)) throw 36;
    acceptExternalMessage();
    st.seqno += 1;
    st.price = req.price;
    contract.setData(st.toCell());
}

get fun price() { return Storage.fromCell(contract.getData()).price }

// guarded.tolk without its checks: anybody changes the owner, the price and the code and takes the money, an external message
// needs no signature and no counter. `contract-check --standard` must show none of the rules these break.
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
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        SetPrice => {
            st.price = msg.price;
            contract.setData(st.toCell());
        }
        Pay => {
            val out = createMessage({ bounce: false, value: msg.amount, dest: msg.to });
            out.send(SEND_MODE_REGULAR);
        }
        SetCode => {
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
    inMsg.skipBits(512);
    val req = SignedBody.fromSlice(inMsg);
    var st = Storage.fromCell(contract.getData());
    assert (blockchain.now() < req.validUntil) throw 35;
    acceptExternalMessage();
    st.seqno += 1;
    st.price = req.price;
    contract.setData(st.toCell());
}

get fun price() { return Storage.fromCell(contract.getData()).price }

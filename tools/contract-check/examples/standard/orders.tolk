// A contract that keeps tokens in a token wallet and moves them at anybody's word: `contract-check --standard` must say so, though no TON leave it
// but those that came. Its twin orders-owner.tolk asks for its owner first.
import "@stdlib/gas-payments"

struct Storage {
    owner: address
    wallet: address
}

struct (0x10000001) SetOwner { owner: address }
struct (0x10000006) PayOut { amount: coins  to: address }

type Msg = SetOwner | PayOut

// TEP-74
struct (0x0f8a7ea5) AskToTransfer {
    queryId: uint64
    jettonAmount: coins
    transferRecipient: address
    sendExcessesTo: address?
    customPayload: cell?
    forwardTonAmount: coins
    forwardPayload: bool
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
        PayOut => {
            val out = createMessage({ bounce: true, value: 0, dest: st.wallet, body: AskToTransfer {
                queryId: 0, jettonAmount: msg.amount, transferRecipient: msg.to, sendExcessesTo: msg.to, customPayload: null, forwardTonAmount: 0, forwardPayload: false } });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun wallet() { return Storage.fromCell(contract.getData()).wallet }

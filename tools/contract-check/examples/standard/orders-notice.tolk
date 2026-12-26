// orders-back.tolk that asks whether the notice comes from its own token wallet, as an exchange must. Only addresses of its data make it send, that is proved;
// but the wallet writes whenever somebody sends the contract tokens: `contract-check --standard` must name it, not answer `proved`.
import "@stdlib/gas-payments"

struct Storage {
    owner: address
    wallet: address
}

struct (0x10000001) SetOwner { owner: address }
struct (0x7362d09c) TransferNotification { queryId: uint64  jettonAmount: coins  transferInitiator: address }

type Msg = SetOwner | TransferNotification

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
        TransferNotification => {
            assert (in.senderAddress == st.wallet) throw 402;
            val out = createMessage({ bounce: true, value: 0, dest: in.senderAddress, body: AskToTransfer {
                queryId: 0, jettonAmount: msg.jettonAmount, transferRecipient: msg.transferInitiator, sendExcessesTo: msg.transferInitiator, customPayload: null, forwardTonAmount: 0, forwardPayload: false } });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun wallet() { return Storage.fromCell(contract.getData()).wallet }

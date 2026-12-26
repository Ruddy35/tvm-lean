// A contract that answers a notice of tokens that came with the order to send them on, back to whoever brought the notice: whatever others make it send
// goes back to the one who wrote (`Tx.SendsBack`), and yet a stranger moves its tokens, by way of its own token wallet, which it takes at its word:
// `contract-check --standard` must not answer `proved`.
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
            val out = createMessage({ bounce: true, value: 0, dest: in.senderAddress, body: AskToTransfer {
                queryId: 0, jettonAmount: msg.jettonAmount, transferRecipient: msg.transferInitiator, sendExcessesTo: msg.transferInitiator, customPayload: null, forwardTonAmount: 0, forwardPayload: false } });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}

get fun wallet() { return Storage.fromCell(contract.getData()).wallet }

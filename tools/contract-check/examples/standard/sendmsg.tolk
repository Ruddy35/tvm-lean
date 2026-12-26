// `SENDMSG`: the fee of a message told, the message sent or not as the bit 1024 of the mode says. `contract-check --standard` must know which: the
// operation 0x30000001 asks for the fee and sends nothing (anybody may), 0x30000002 sends and is the owner's, 0x30000003 sends
// and is anybody's.
struct Storage { owner: address }

struct (0x30000001) Ask {}
struct (0x30000002) Pay { amount: coins }
struct (0x30000003) Answer {}
type Message = Ask | Pay | Answer

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    val st = Storage.fromCell(contract.getData());
    val msg = lazy Message.fromSlice(in.body);
    match (msg) {
        Ask => {
            val m = createMessage({ bounce: false, value: ton("0.01"), dest: in.senderAddress });
            assert (m.estimateFeeWithoutSending(64) < ton("1")) throw 71;
        }
        Pay => {
            assert (in.senderAddress == st.owner) throw 73;
            val m = createMessage({ bounce: false, value: msg.amount, dest: st.owner });
            assert (m.sendAndEstimateFee(1) < ton("1")) throw 72;
        }
        Answer => {
            val m = createMessage({ bounce: false, value: 0, dest: in.senderAddress });
            m.sendAndEstimateFee(64);
        }
        else => throw 0xFFFF
    }
}

// It pays itself for the gas of any message that reaches it (ACCEPT), and gives back what came: a stranger has it count.
import "@stdlib/gas-payments"
struct Storage { owner: address }
struct (0x5a000001) Count { n: uint32 }
struct (0x5a000002) SetOwner { owner: address }
type Msg = Count | SetOwner

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Count => {
            acceptExternalMessage();
            var n = msg.n;
            while (n > 0) { n -= 1; }
            createMessage({ bounce: false, value: 0, dest: in.senderAddress }).send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE | SEND_MODE_PAY_FEES_SEPARATELY);
        }
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 73;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

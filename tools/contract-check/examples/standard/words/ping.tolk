// Whoever pings it gets back what is left of his message: the contract puts aside what it had before and sends the rest, with `destroy if nothing is left` in the mode. Once its own
// balance is eaten up by rent, a stranger's ping deletes the account with all its data, and anybody deploys it anew with those it had on the first day: its first owner is the owner again.
struct Storage { owner: address }
struct (0x5d000001) Ping {}
struct (0x5d000002) SetOwner { owner: address }
type Msg = Ping | SetOwner

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Ping => {
            reserveToncoinsOnBalance(contract.getOriginalBalance() - in.valueCoins, RESERVE_MODE_EXACT_AMOUNT);
            createMessage({ bounce: false, value: 0, dest: in.senderAddress }).send(SEND_MODE_CARRY_ALL_BALANCE | SEND_MODE_DESTROY);
        }
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 73;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

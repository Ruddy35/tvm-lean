// Anybody leaves a cell in it for a few hundredths of a TON; its rent is paid by the contract, every year anew.
struct Storage { owner: address  page: cell }
struct (0x59000001) Write { page: cell }
struct (0x59000002) SetOwner { owner: address }
type Msg = Write | SetOwner

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Write => { st.page = msg.page; contract.setData(st.toCell()); }
        SetOwner => {
            assert (in.senderAddress == st.owner) throw 73;
            st.owner = msg.owner;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

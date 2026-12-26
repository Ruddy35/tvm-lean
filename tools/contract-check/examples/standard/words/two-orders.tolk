// Two owners by two ways: one an address of the data, the other known by the hash of his address. Anybody can put his own hash there.
struct Storage { admin: address  heir: uint256 }
struct (0x56000001) SetHeir { heir: uint256 }
struct (0x56000002) Inherit { }
struct (0x56000003) SetAdmin { admin: address }
type Msg = SetHeir | Inherit | SetAdmin

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        SetHeir => { st.heir = msg.heir; contract.setData(st.toCell()); }
        Inherit => {
            assert (beginCell().storeAddress(in.senderAddress).endCell().hash() == st.heir) throw 73;
            createMessage({ bounce: false, value: 0, dest: in.senderAddress }).send(SEND_MODE_CARRY_ALL_BALANCE);
        }
        SetAdmin => {
            assert (in.senderAddress == st.admin) throw 73;
            st.admin = msg.admin;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

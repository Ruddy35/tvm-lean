// Settings only the admin changes, with a bound on the fee; the admin itself may be changed: an
// address of the message stored as the data. The fee never exceeds 10%.
struct Storage {
    admin: address
    paused: bool
    feeBps: uint16
}

fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x5f3a1b01) SetFee { feeBps: uint16 }
struct (0x5f3a1b02) SetPaused { paused: bool }
struct (0x5f3a1b03) ChangeAdmin { newAdmin: address }

type Msg = SetFee | SetPaused | ChangeAdmin

const MAX_FEE_BPS = 1000

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    val msg = lazy Msg.fromSlice(in.body);
    var st = Storage.load();
    assert (in.senderAddress == st.admin) throw 401;
    match (msg) {
        SetFee => {
            assert (msg.feeBps <= MAX_FEE_BPS) throw 402;
            st.feeBps = msg.feeBps;
        }
        SetPaused => st.paused = msg.paused,
        ChangeAdmin => st.admin = msg.newAdmin,
        else => throw 0xFFFF
    }
    st.save();
}

get fun fee() { return Storage.load().feeBps }

// Exercises the layouts of data: an address, an optional one, an amount, a dictionary, a nested cell.
struct Info { code: cell  version: uint16 }
struct Storage {
    admin: address
    pending: address?
    fee: coins
    entries: map<uint64, uint32>
    info: Cell<Info>
}
fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x00000001) SetFee { fee: coins }
struct (0x00000002) Propose { who: address? }
struct (0x00000003) Put { key: uint64  value: uint32 }
type Msg = SetFee | Propose | Put

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        SetFee => {
            var st = Storage.load();
            assert (in.senderAddress == st.admin) throw 401;
            st.fee = msg.fee;
            st.save();
        }
        Propose => {
            var st = Storage.load();
            assert (in.senderAddress == st.admin) throw 401;
            st.pending = msg.who;
            st.save();
        }
        Put => {
            var st = Storage.load();
            assert (in.valueCoins >= st.fee) throw 402;
            st.entries.set(msg.key, msg.value);
            st.save();
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}
get fun version() { return Storage.load().info.load().version }

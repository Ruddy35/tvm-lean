// A dictionary whose values have a layout: tariffs by number, each with a fee the owner sets and a counter.
struct Tariff { feeBps: uint16  uses: uint32 }
struct Storage {
    owner: address
    tariffs: map<uint32, Tariff>
}
fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x00000001) SetTariff { id: uint32  feeBps: uint16 }
struct (0x00000002) DropTariff { id: uint32 }
struct (0x00000003) Use { id: uint32 }
type Msg = SetTariff | DropTariff | Use

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        SetTariff => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            assert (msg.feeBps <= 1000) throw 402;
            st.tariffs.set(msg.id, { feeBps: msg.feeBps, uses: 0 });
            st.save();
        }
        DropTariff => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            st.tariffs.delete(msg.id);
            st.save();
        }
        Use => {
            var st = Storage.load();
            val r = st.tariffs.get(msg.id);
            assert (r.isFound) throw 404;
            var t = r.loadValue();
            t.uses += 1;
            st.tariffs.set(msg.id, t);
            st.save();
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}
get fun fee(id: int) { return Storage.load().tariffs.get(id).loadValue().feeBps }

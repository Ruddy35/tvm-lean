// A tab: a client pays in ahead, an worker charges for his work, the client may close it and gets the rest back.
struct Storage { client: address  worker: address  credit: coins  charged: coins }
fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

const GAS = ton("0.05")

struct (0x00000101) TopUp { queryId: uint64 }
struct (0x00000102) Charge { queryId: uint64  amount: coins }
struct (0x00000103) Close { queryId: uint64 }
type Msg = TopUp | Charge | Close

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        TopUp => {
            var st = Storage.load();
            assert (in.valueCoins > GAS) throw 101;
            st.credit += in.valueCoins - GAS;
            st.save();
        }
        Charge => {
            var st = Storage.load();
            assert (in.senderAddress == st.worker) throw 401;
            assert (msg.amount <= st.credit + GAS) throw 102;
            st.credit -= min(msg.amount, st.credit);
            st.charged += msg.amount;
            st.save();
            val out = createMessage({ bounce: false, value: msg.amount, dest: st.worker });
            out.send(SEND_MODE_REGULAR);
        }
        Close => {
            var st = Storage.load();
            assert (in.senderAddress == st.client) throw 401;
            val rest = st.credit;
            st.credit = 0;
            st.save();
            val out = createMessage({ bounce: false, value: rest, dest: st.client });
            out.send(SEND_MODE_REGULAR);
        }
        else => { assert (in.body.isEmpty()) throw 0xFFFF; }
    }
}
get fun credit() { return Storage.load().credit }

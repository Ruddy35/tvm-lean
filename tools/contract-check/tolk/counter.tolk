// A counter with an owner who withdraws: dispatch over a lazy union, the owner's address read from
// the data, an outgoing message. The owner never changes.
struct Storage {
    owner: address
    counter: uint64
}

fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x00000001) Increase { by: uint32 }
struct (0x00000002) Withdraw { amount: coins }

type Msg = Increase | Withdraw

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Increase => {
            var st = Storage.load();
            st.counter += msg.by;
            st.save();
        }
        Withdraw => {
            val st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            val out = createMessage({ bounce: BounceMode.NoBounce, value: msg.amount, dest: st.owner });
            out.send(SEND_MODE_REGULAR);
        }
        else => {
            assert (in.body.isEmpty()) throw 0xFFFF;
        }
    }
}

get fun counter() { return Storage.load().counter }

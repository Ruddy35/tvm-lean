// A registry of keys the owner edits: a map with integer keys in the data, set and deleted, and one
// entry read back. The owner never changes.
struct Entry { value: uint64  updatedAt: uint32 }

struct Storage {
    owner: address
    entries: map<uint32, Entry>
}

fun Storage.load() { return Storage.fromCell(contract.getData()) }
fun Storage.save(self) { contract.setData(self.toCell()) }

struct (0x71000001) Put { key: uint32  value: uint64 }
struct (0x71000002) Remove { key: uint32 }
struct (0x71000003) Ask { key: uint32 }
struct (0x71000004) Answer { key: uint32  value: uint64 }

type Msg = Put | Remove | Ask

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Put => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            st.entries.set(msg.key, { value: msg.value, updatedAt: blockchain.now() });
            st.save();
        }
        Remove => {
            var st = Storage.load();
            assert (in.senderAddress == st.owner) throw 401;
            assert (st.entries.delete(msg.key)) throw 404;
            st.save();
        }
        Ask => {
            val st = Storage.load();
            val e = st.entries.get(msg.key);
            assert (e.isFound) throw 404;
            val out = createMessage({
                bounce: BounceMode.NoBounce,
                value: 0,
                dest: in.senderAddress,
                body: Answer { key: msg.key, value: e.loadValue().value },
            });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => throw 0xFFFF
    }
}

get fun value(key: uint32) { return Storage.load().entries.mustGet(key).value }

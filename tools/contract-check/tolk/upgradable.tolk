// An upgradable contract: the admin installs new code and data. The admin's address never changes
// while the code is this one, and a new code comes from a message of 0x4a000001.
struct Storage {
    admin: address
    version: uint32
}

struct (0x4a000001) Upgrade { newVersion: uint32  newCode: cell }
struct (0x4a000002) Ping {}

type Msg = Upgrade | Ping

fun onInternalMessage(in: InMessage) {
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Upgrade => {
            var st = Storage.fromCell(contract.getData());
            assert (in.senderAddress == st.admin) throw 401;
            assert (msg.newVersion > st.version) throw 402;
            st.version = msg.newVersion;
            contract.setData(st.toCell());
            contract.setCodePostponed(msg.newCode);
        }
        Ping => {
            val out = createMessage({
                bounce: BounceMode.NoBounce, value: 0, dest: in.senderAddress,
                body: Storage.fromCell(contract.getData()).version,
            });
            out.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE);
        }
        else => throw 0xFFFF
    }
}

get fun version() { return Storage.fromCell(contract.getData()).version }

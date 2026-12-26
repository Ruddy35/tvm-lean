// Names of the data that are numbers: the owner's account, in the workchain 0 (0x41000001) or in any (0x41000002), a key of a dictionary of the data (0x41000003: its signers).
struct Storage { version: uint8, account: uint256, votes: uint32, signers: dict }

struct (0x41000001) Set { votes: uint32 }
struct (0x41000002) Upgrade { code: cell }
struct (0x41000003) Vote { signature: bits512, signed: RemainingBitsAndRefs }
type Message = Set | Upgrade | Vote

fun dict.valueAt(self, len: int, key: int): (slice?, bool) asm(key self len) "DICTUGET" "NULLSWAPIFNOT"

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val (wc, account) = in.senderAddress.getWorkchainAndHash();
    val msg = lazy Message.fromSlice(in.body);
    match (msg) {
        Set => {
            assert ((wc == 0) & (account == st.account)) throw 73;
            st.votes = msg.votes;
            contract.setData(st.toCell());
        }
        Upgrade => {
            assert (account == st.account) throw 73;
            contract.setCodePostponed(msg.code);
        }
        Vote => {
            val (value, found) = st.signers.valueAt(32, msg.signed.preloadUint(32));
            assert (found) throw 41;
            assert (isSliceSignatureValid(msg.signed, msg.signature as slice, value!.preloadUint(256))) throw 74;
            st.votes += 1;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

// Whom the configuration of the network names, as the elector and the config contract check it: 0x40000001 is the elector's (the account in the parameter 1,
// in the masterchain), 0x40000002 the config contract's (parameter 0), 0x40000003 is signed by a validator of the current set (a key of the
// dictionary in the parameter 34). `contract-check --standard` must name them, and nobody else.
struct Storage { counter: uint32, votes: uint32 }

struct (0x40000001) Elected { counter: uint32 }
struct (0x40000002) Upgrade { code: cell }
struct (0x40000003) Vote { signature: bits512, signed: RemainingBitsAndRefs }
type Message = Elected | Upgrade | Vote

struct ValidatorSet { tag: uint8, since: uint32, until: uint32, total: uint16, main: uint16, weight: uint64, list: dict }

fun dict.valueAt(self, len: int, key: int): (slice?, bool) asm(key self len) "DICTUGET" "NULLSWAPIFNOT"

@inline_ref
fun keyOf(index: int): int {
    val set = ValidatorSet.fromCell(blockchain.configParam(34)!);
    assert (set.tag == 0x12) throw 40;
    val (value, found) = set.list.valueAt(16, index);
    assert (found) throw 41;
    var s = value!;
    assert ((s.loadUint(8) & ~0x20) == 0x53) throw 42;
    assert (s.loadUint(32) == 0x8e81278a) throw 42;
    return s.loadUint(256);
}

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val (wc, account) = in.senderAddress.getWorkchainAndHash();
    val msg = lazy Message.fromSlice(in.body);
    match (msg) {
        Elected => {
            assert (wc == -1) throw 71;
            val named = blockchain.configParam(1);
            assert (named != null) throw 72;
            assert (account == named.beginParse().preloadUint(256)) throw 73;
            st.counter = msg.counter;
            contract.setData(st.toCell());
        }
        Upgrade => {
            val named = blockchain.configParam(0);
            if (named == null) { return; }
            if ((wc + 1 != 0) | (account != named.beginParse().preloadUint(256))) { return; }
            contract.setCodePostponed(msg.code);
        }
        Vote => {
            val index = msg.signed.preloadUint(16);
            assert (isSliceSignatureValid(msg.signed, msg.signature as slice, keyOf(index))) throw 74;
            st.votes += 1;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

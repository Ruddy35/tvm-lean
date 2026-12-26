// Nothing comes from outside the network. Of three keys two must have signed: the good signatures are counted without a jump. Nothing keeps the order from being brought again.
struct Storage { votes: uint32  owner: address  keys: cell }
struct Keys { a: uint256  b: uint256  c: uint256 }
struct (0x57000001) Vote { sigs: cell  signed: cell }
struct (0x57000002) Reset {}
type Msg = Vote | Reset

fun good(hash: uint256, sig: slice, key: uint256): int asm "CHKSIGNU"

fun onInternalMessage(in: InMessage) {
    if (in.body.isEmpty()) { return; }
    var st = Storage.fromCell(contract.getData());
    val msg = lazy Msg.fromSlice(in.body);
    match (msg) {
        Vote => {
            val hash = msg.signed.hash();
            var s = msg.sigs.beginParse();
            val s1 = s.loadBits(512);
            var t = s.loadRef().beginParse();
            val s2 = t.loadBits(512);
            var u = t.loadRef().beginParse();
            val s3 = u.loadBits(512);
            var k = st.keys.beginParse();
            val n = good(hash, s1, k.loadUint(256)) + good(hash, s2, k.loadUint(256)) + good(hash, s3, k.loadUint(256));
            assert (n <= -2) throw 74;
            st.votes += 1;
            contract.setData(st.toCell());
        }
        Reset => {
            assert (in.senderAddress == st.owner) throw 73;
            st.votes = 0;
            contract.setData(st.toCell());
        }
        else => throw 0xFFFF
    }
}

// A wallet driven by signed external messages: signature over the rest of the body, seqno, expiry,
// messages from references. The public key and the id never change.
import "@stdlib/gas-payments"

struct Storage {
    seqno: uint32
    walletId: uint32
    publicKey: uint256
}

struct SignedBody {
    walletId: uint32
    validUntil: uint32
    seqno: uint32
    sendMode: uint8
}

fun onInternalMessage(_in: InMessage) {}

fun onExternalMessage(inMsg: slice) {
    val signature = inMsg.loadBits(512);
    val signedHash = inMsg.hash();
    val req = inMsg.loadAny<SignedBody>();
    val st = Storage.fromCell(contract.getData());
    assert (blockchain.now() < req.validUntil) throw 35;
    assert (req.seqno == st.seqno) throw 33;
    assert (req.walletId == st.walletId) throw 34;
    assert (isSignatureValid(signedHash, signature, st.publicKey)) throw 36;
    acceptExternalMessage();
    contract.setData(Storage { seqno: st.seqno + 1, walletId: st.walletId, publicKey: st.publicKey }.toCell());
    commitContractDataAndActions();
    if (inMsg.remainingRefsCount() != 0) {
        sendRawMessage(inMsg.loadRef(), req.sendMode | SEND_MODE_IGNORE_ERRORS);
    }
}

get fun seqno() { return Storage.fromCell(contract.getData()).seqno }
get fun get_public_key() { return Storage.fromCell(contract.getData()).publicKey }

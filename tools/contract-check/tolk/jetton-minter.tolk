// A jetton minter (TEP-74) as written for Tolk 1.4: mint deploys a wallet by its StateInit, a burn is
// accepted from the wallet's address only. The code of the wallets never changes.
struct MinterStorage {
    totalSupply: coins
    admin: address?
    content: cell
    walletCode: cell
}

fun MinterStorage.load() { return MinterStorage.fromCell(contract.getData()) }
fun MinterStorage.save(self) { contract.setData(self.toCell()) }

struct WalletStorage { jettonBalance: coins  ownerAddress: address  minterAddress: address }

struct (0x00000015) MintNewJettons {
    queryId: uint64
    recipient: address
    tonAmount: coins
    transferMsg: cell
    amount: coins
}

struct (0x7bdd97de) BurnNotificationForMinter {
    queryId: uint64
    jettonAmount: coins
    burnInitiator: address
    sendExcessesTo: address?
}

struct (0x00000003) ChangeAdmin { queryId: uint64  newAdmin: address }
struct (0x00000004) ChangeContent { queryId: uint64  newContent: cell }
struct (0xd53276db) ReturnExcessesBack { queryId: uint64 }

type AllowedMessage = MintNewJettons | BurnNotificationForMinter | ChangeAdmin | ChangeContent

fun walletOf(owner: address, minter: address, code: cell): AutoDeployAddress {
    val empty: WalletStorage = { jettonBalance: 0, ownerAddress: owner, minterAddress: minter };
    return { stateInit: { code, data: empty.toCell() } };
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy AllowedMessage.fromSlice(in.body);
    match (msg) {
        BurnNotificationForMinter => {
            var st = MinterStorage.load();
            assert (in.senderAddress ==
                walletOf(msg.burnInitiator, contract.getAddress(), st.walletCode).calculateAddress()) throw 74;
            st.totalSupply -= msg.jettonAmount;
            st.save();
            if (msg.sendExcessesTo != null) {
                val excesses = createMessage({
                    bounce: BounceMode.NoBounce,
                    value: 0,
                    dest: msg.sendExcessesTo,
                    body: ReturnExcessesBack { queryId: msg.queryId }
                });
                excesses.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE | SEND_MODE_IGNORE_ERRORS);
            }
        }
        MintNewJettons => {
            var st = MinterStorage.load();
            assert (st.admin != null && in.senderAddress == st.admin) throw 73;
            st.totalSupply += msg.amount;
            st.save();
            val deploy = createMessage({
                bounce: BounceMode.Only256BitsOfBody,
                value: msg.tonAmount,
                dest: walletOf(msg.recipient, contract.getAddress(), st.walletCode),
                body: msg.transferMsg,
            });
            deploy.send(SEND_MODE_PAY_FEES_SEPARATELY);
        }
        ChangeAdmin => {
            var st = MinterStorage.load();
            assert (st.admin != null && in.senderAddress == st.admin) throw 73;
            st.admin = msg.newAdmin;
            st.save();
        }
        ChangeContent => {
            var st = MinterStorage.load();
            assert (st.admin != null && in.senderAddress == st.admin) throw 73;
            st.content = msg.newContent;
            st.save();
        }
        else => assert (in.body.isEmpty()) throw 0xFFFF
    }
}

get fun get_wallet_address(owner: address): address {
    val st = MinterStorage.load();
    return walletOf(owner, contract.getAddress(), st.walletCode).calculateAddress();
}

// A jetton wallet (TEP-74) as written for Tolk 1.4: the transfer deploys the recipient's wallet (its
// address the hash of its StateInit), the bounced transfer restores the balance. The owner, the
// minter never change.
struct WalletStorage {
    jettonBalance: coins
    ownerAddress: address
    minterAddress: address
}

fun WalletStorage.load() { return WalletStorage.fromCell(contract.getData()) }
fun WalletStorage.save(self) { contract.setData(self.toCell()) }

type ForwardPayload = RemainingBitsAndRefs

struct (0x0f8a7ea5) AskToTransfer {
    queryId: uint64
    jettonAmount: coins
    transferRecipient: address
    sendExcessesTo: address?
    customPayload: cell?
    forwardTonAmount: coins
    forwardPayload: ForwardPayload
}

struct (0x178d4519) InternalTransferStep {
    queryId: uint64
    jettonAmount: coins
    transferInitiator: address?
    sendExcessesTo: address?
    forwardTonAmount: coins
    forwardPayload: ForwardPayload
}

struct (0x7362d09c) TransferNotificationForRecipient {
    queryId: uint64
    jettonAmount: coins
    transferInitiator: address?
    forwardPayload: ForwardPayload
}

struct (0x595f07bc) AskToBurn {
    queryId: uint64
    jettonAmount: coins
    sendExcessesTo: address?
    customPayload: cell?
}

struct (0x7bdd97de) BurnNotificationForMinter {
    queryId: uint64
    jettonAmount: coins
    burnInitiator: address
    sendExcessesTo: address?
}

struct (0xd53276db) ReturnExcessesBack { queryId: uint64 }

type AllowedMessage = AskToTransfer | InternalTransferStep | AskToBurn
type BouncedMessage = InternalTransferStep | BurnNotificationForMinter

fun walletOf(owner: address, minter: address): AutoDeployAddress {
    val empty: WalletStorage = { jettonBalance: 0, ownerAddress: owner, minterAddress: minter };
    return { stateInit: { code: contract.getCode(), data: empty.toCell() } };
}

struct BouncedStep { op: uint32  queryId: uint64  amount: coins }

fun onBouncedMessage(in: InMessageBounced) {
    in.bouncedBody.skipBouncedPrefix();
    val step = BouncedStep.fromSlice(in.bouncedBody, { assertEndAfterReading: false });
    assert (step.op == 0x178d4519 || step.op == 0x7bdd97de) throw 0xFFFF;
    var st = WalletStorage.load();
    st.jettonBalance += step.amount;
    st.save();
}

fun onInternalMessage(in: InMessage) {
    val msg = lazy AllowedMessage.fromSlice(in.body);
    match (msg) {
        InternalTransferStep => {
            var st = WalletStorage.load();
            if (in.senderAddress != st.minterAddress) {
                assert (in.senderAddress == walletOf(msg.transferInitiator!, st.minterAddress).calculateAddress())
                    throw 74;
            }
            st.jettonBalance += msg.jettonAmount;
            st.save();
            if (msg.forwardTonAmount != 0) {
                val notify = createMessage({
                    bounce: BounceMode.NoBounce,
                    value: msg.forwardTonAmount,
                    dest: st.ownerAddress,
                    body: TransferNotificationForRecipient {
                        queryId: msg.queryId,
                        jettonAmount: msg.jettonAmount,
                        transferInitiator: msg.transferInitiator,
                        forwardPayload: msg.forwardPayload
                    }
                });
                notify.send(SEND_MODE_PAY_FEES_SEPARATELY);
            }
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
        AskToTransfer => {
            assert (msg.forwardPayload.remainingBitsCount() != 0) throw 708;
            var st = WalletStorage.load();
            assert (in.senderAddress == st.ownerAddress) throw 73;
            assert (st.jettonBalance >= msg.jettonAmount) throw 47;
            st.jettonBalance -= msg.jettonAmount;
            st.save();
            val deploy = createMessage({
                bounce: BounceMode.Only256BitsOfBody,
                value: 0,
                dest: walletOf(msg.transferRecipient, st.minterAddress),
                body: InternalTransferStep {
                    queryId: msg.queryId,
                    jettonAmount: msg.jettonAmount,
                    transferInitiator: st.ownerAddress,
                    sendExcessesTo: msg.sendExcessesTo,
                    forwardTonAmount: msg.forwardTonAmount,
                    forwardPayload: msg.forwardPayload,
                }
            });
            deploy.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE | SEND_MODE_BOUNCE_ON_ACTION_FAIL);
        }
        AskToBurn => {
            var st = WalletStorage.load();
            assert (in.senderAddress == st.ownerAddress) throw 73;
            assert (st.jettonBalance >= msg.jettonAmount) throw 47;
            st.jettonBalance -= msg.jettonAmount;
            st.save();
            val notify = createMessage({
                bounce: BounceMode.Only256BitsOfBody,
                value: 0,
                dest: st.minterAddress,
                body: BurnNotificationForMinter {
                    queryId: msg.queryId,
                    jettonAmount: msg.jettonAmount,
                    burnInitiator: st.ownerAddress,
                    sendExcessesTo: msg.sendExcessesTo,
                }
            });
            notify.send(SEND_MODE_CARRY_ALL_REMAINING_MESSAGE_VALUE | SEND_MODE_BOUNCE_ON_ACTION_FAIL);
        }
        else => assert (in.body.isEmpty()) throw 0xFFFF
    }
}

get fun get_wallet_data() {
    val st = WalletStorage.load();
    return (st.jettonBalance, st.ownerAddress, st.minterAddress, contract.getCode());
}

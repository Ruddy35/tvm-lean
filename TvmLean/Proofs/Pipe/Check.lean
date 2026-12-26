import TvmLean.Proofs.Pipe.Rule
import TvmLean.Transaction.Config
import TvmLean.Proofs.Exec.Spec.CellIntVar

/-!
# A rule of the pipeline decided on a concrete transaction

`Rule.check r e old new acts outs` computes what the rule `r` says of a transaction whose messages are `outs`; `false` is a
proof that it is broken (`Rule.not_holds_of_check`), given that the messages are of the transaction (`Tx.Sent`, what
`Tx.TookEffect` says of every one). It never says that a rule holds: a rule on every message `Sent` allows is about more
than the ones there were. `Rule.speaks`: the premise is true of the transaction (`Rule.premise_of_speaks`).

The values of the fields come from `Shape.read`, which finds those of `Shape.Reads` if there are any (`Shape.read_of_reads`).
A condition that can be decided one way only (what is sent) has its place: `Cond.okFor`.
-/

namespace TvmLean.Pipe

open TvmLean.Layout (Field Addr)

/-! ## The fields read -/

/-- One field at the start of these bits and references: its value, and what is after it. -/
def Ty.read : Ty → BitString → Array Cell → Option (Val × BitString × Array Cell)
  | .uint n, b, r => if n ≤ b.size then some (.num (bitsToNat (b.extract 0 n)), b.extract n b.size, r) else none
  | .int n, b, r => if n ≤ b.size then some (.int (bitsToIntSignedTwos (b.extract 0 n)), b.extract n b.size, r) else none
  | .coins, b, r =>
    let n := bitsToNat (b.extract 0 4)
    let x := bitsToNat (b.extract 4 (4 + n * 8))
    if 4 + n * 8 ≤ b.size ∧ (natLenBits x + 7) / 8 = n then some (.num x, b.extract (4 + n * 8) b.size, r) else none
  | .addr, b, r =>
    if 267 ≤ b.size ∧ b.extract 0 3 = #[true, false, false] then
      some (.addr ⟨bitsToIntSignedTwos (b.extract 3 11), bitsToNat (b.extract 11 267)⟩, b.extract 267 b.size, r) else none
  | .optAddr, b, r =>
    if b.extract 0 2 = #[false, false] then some (.optAddr none, b.extract 2 b.size, r)
    else if 267 ≤ b.size ∧ b.extract 0 3 = #[true, false, false] then
      some (.optAddr (some ⟨bitsToIntSignedTwos (b.extract 3 11), bitsToNat (b.extract 11 267)⟩), b.extract 267 b.size, r) else none
  | .cell, b, r => if 1 ≤ r.size then some (.cell r[0]!, b, r.extract 1 r.size) else none
  | .dict _, b, r =>
    if b.extract 0 1 = #[false] then some (.dict none, b.extract 1 b.size, r)
    else if b.extract 0 1 = #[true] ∧ 1 ≤ r.size then some (.dict (some r[0]!), b.extract 1 b.size, r.extract 1 r.size) else none

/-- These fields one after another. -/
def readTys : List Ty → BitString → Array Cell → Option (List Val × BitString × Array Cell)
  | [], b, r => some ([], b, r)
  | t :: ts, b, r => match t.read b r with
    | none => none
    | some (v, b, r) => match readTys ts b r with
      | none => none
      | some (vs, b, r) => some (v :: vs, b, r)

/-- The fields of a part in its cell. -/
def Part.read (p : Part) (c : Cell) : Option (List Val) :=
  if c.special then none else
    match readTys p.tys c.bits c.refs with
    | some (vs, b, r) => if p.exact && !(b.isEmpty && r.isEmpty) then none else some vs
    | none => none

/-- The fields of the parts, after those read before. -/
def readParts (data : Cell) : Shape → List Val → Option (List Val)
  | [], acc => some acc
  | p :: ps, acc => match cellOf data acc p.slot with
    | none => none
    | some c => match p.read c with
      | none => none
      | some vs => readParts data ps (acc ++ vs)

/-- **The values of the fields of the data.** -/
def Shape.read (s : Shape) (data : Cell) : Option (List Val) := readParts data s []

/-- A type of a field that says something of its bits. -/
def Ty.fine : Ty → Bool
  | .int n => 0 < n
  | _ => true

/-- The types are fine, and a cell is a field before it. -/
def Shape.fine : Shape → Nat → Bool
  | [], _ => true
  | p :: ps, k => p.tys.all Ty.fine && (match p.slot with | none => true | some i => decide (i < k)) && Shape.fine ps (k + p.tys.length)

theorem extract_left {A B : BitString} {n : Nat} (h : A.size = n) : (A ++ B).extract 0 n = A := by
  subst h; simp

theorem extract_right {A B : BitString} {n : Nat} (h : A.size = n) : (A ++ B).extract n (A ++ B).size = B := by
  subst h
  rw [Array.extract_append]
  simp

theorem extract_mid {A B R : BitString} {i j a : Nat} (h : A.size = a) (hi : a ≤ i) (hB : B.extract (i - a) (j - a) = R) :
    (A ++ B).extract i j = R := by
  subst h hB
  rw [Array.extract_append, Array.extract_eq_empty_of_le (by omega), Array.empty_append]

theorem first_ref (c : Cell) (r : Array Cell) : (#[c] ++ r)[0]! = c ∧ (#[c] ++ r).extract 1 (#[c] ++ r).size = r := by
  constructor
  · rw [getElem!_pos (#[c] ++ r) 0 (by rw [Array.size_append]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right 1 _))]
    simp
  · simp

theorem addr_read (a : Addr) (ha : a.Ok) (b : BitString) :
    267 ≤ (a.bits ++ b).size ∧ (a.bits ++ b).extract 0 3 = #[true, false, false] ∧
      (⟨bitsToIntSignedTwos ((a.bits ++ b).extract 3 11), bitsToNat ((a.bits ++ b).extract 11 267)⟩ : Addr) = a ∧
      (a.bits ++ b).extract 267 (a.bits ++ b).size = b := by
  have hs := a.bits_size
  have h8 : (twosBits a.workchain 8).size = 8 := twosBits_size _ _
  have h256 : (natToBits a.hash 256).size = 256 := natToBits_size _ _
  have e : a.bits ++ b = #[true, false, false] ++ (twosBits a.workchain 8 ++ (natToBits a.hash 256 ++ b)) := by
    simp only [Addr.bits, Array.append_assoc]
  refine ⟨by rw [Array.size_append]; omega, by rw [e]; exact extract_left rfl, ?_, extract_right hs⟩
  have h1 : (a.bits ++ b).extract 3 11 = twosBits a.workchain 8 := by
    rw [e]; exact extract_mid rfl (by decide) (extract_left h8)
  have h2 : (a.bits ++ b).extract 11 267 = natToBits a.hash 256 := by
    rw [e]; exact extract_mid rfl (by decide) (extract_mid h8 (by decide) (extract_left h256))
  rw [h1, h2, bitsToNat_natToBits_of_lt ha.2, Layout.bitsToIntSignedTwos_twosBits _ _ (by decide) ha.1.1 ha.1.2]

/-- A field is read back: its value, and what is after it. -/
theorem Ty.read_enc {t : Ty} {v : Val} {f : Field} (ht : t.fine = true) (hf : t.field v = some f) (ok : f.Ok) (b : BitString)
    (r : Array Cell) : t.read (f.enc ++ b) (f.refs ++ r) = some (v, b, r) := by
  cases t <;> cases v <;> simp only [Ty.field, reduceCtorEq, Option.some.injEq] at hf <;> subst hf
  case uint.num n x =>
    have hs : (natToBits x n).size = n := natToBits_size _ _
    simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
    rw [if_pos (by rw [Array.size_append]; omega), extract_left hs, extract_right hs, bitsToNat_natToBits_of_lt ok]
  case int.int n x =>
    have hs : (twosBits x n).size = n := twosBits_size _ _
    have h0 : 0 < n := by simpa [Ty.fine] using ht
    simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
    rw [if_pos (by rw [Array.size_append]; omega), extract_left hs, extract_right hs, Layout.bitsToIntSignedTwos_twosBits _ _ h0 ok.1 ok.2]
  case coins.num x =>
    have ok : (natLenBits x + 7) / 8 < 16 := ok
    simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
    generalize hn : (natLenBits x + 7) / 8 = n at ok ⊢
    have h4 : (natToBits n 4).size = 4 := natToBits_size _ _
    have hs : (natToBits x (n * 8)).size = n * 8 := natToBits_size _ _
    have hx : x < 2 ^ (n * 8) :=
      Nat.lt_of_lt_of_le (TvmLean.Spec.lt_two_pow_natLenBits x) (Nat.pow_le_pow_right (by decide) (by omega))
    have e1 : (natToBits n 4 ++ natToBits x (n * 8) ++ b).extract 0 4 = natToBits n 4 := by
      rw [Array.append_assoc]; exact extract_left h4
    have e2 : bitsToNat (natToBits n 4) = n := bitsToNat_natToBits_of_lt ok
    have e3 : (natToBits n 4 ++ natToBits x (n * 8) ++ b).extract 4 (4 + n * 8) = natToBits x (n * 8) := by
      rw [Array.append_assoc]; exact extract_mid h4 (Nat.le_refl _) (by rw [Nat.sub_self, Nat.add_sub_cancel_left]; exact extract_left hs)
    have e4 : (natToBits n 4 ++ natToBits x (n * 8)).size = 4 + n * 8 := by rw [Array.size_append, h4, hs]
    rw [e1, e2, e3, bitsToNat_natToBits_of_lt hx, if_pos ⟨by rw [Array.size_append, e4]; omega, hn⟩, extract_right e4]
  case addr.addr a =>
    obtain ⟨h1, h2, h3, h4⟩ := addr_read a ok b
    simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
    rw [if_pos ⟨h1, h2⟩, h3, h4]
  case optAddr.optAddr a =>
    cases a with
    | none =>
      simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
      rw [if_pos (extract_left (n := 2) rfl), extract_right (n := 2) rfl]
    | some a =>
      obtain ⟨h1, h2, h3, h4⟩ := addr_read a ok b
      simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
      have h0 : (a.bits ++ b).extract 0 2 ≠ #[false, false] := by
        have : (a.bits ++ b).extract 0 2 = #[true, false] := by
          simp only [Addr.bits, Array.append_assoc]
          rw [show (#[true, false, false] : BitString) = #[true, false] ++ #[false] from rfl, Array.append_assoc]
          exact extract_left rfl
        rw [this]; decide
      rw [if_neg h0, if_pos ⟨h1, h2⟩, h3, h4]
  case cell.cell c =>
    simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
    rw [if_pos (by rw [Array.size_append]; exact Nat.le_add_right _ _), (first_ref c r).1, (first_ref c r).2]
  case dict.dict r' =>
    cases r' with
    | none =>
      simp only [Field.enc, Field.refs, Ty.read, Array.empty_append]
      rw [if_pos (extract_left (n := 1) rfl), extract_right (n := 1) rfl]
    | some c =>
      simp only [Field.enc, Field.refs, Ty.read]
      have h1 : (#[true] ++ b : BitString).extract 0 1 = #[true] := extract_left rfl
      rw [if_neg (by rw [h1]; decide), if_pos ⟨h1, by rw [Array.size_append]; exact Nat.le_add_right _ _⟩, extract_right (n := 1) rfl,
        (first_ref c r).1, (first_ref c r).2]

/-- The fields of a cell are read back. -/
theorem readTys_bitsOf : ∀ {ts : List Ty} {vs : List Val} {fs : List Field}, ts.all Ty.fine = true → fields ts vs = some fs → Layout.OkAll fs →
    ∀ (b : BitString) (r : Array Cell), readTys ts (Layout.bitsOf fs ++ b) (Layout.refsOf fs ++ r) = some (vs, b, r)
  | [], [], fs, _, hf, _, b, r => by
    simp only [fields, Option.some.injEq] at hf
    subst hf
    simp [Layout.bitsOf, Layout.refsOf, readTys]
  | t :: ts, v :: vs, fs, ht, hf, ok, b, r => by
    simp only [fields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
    obtain ⟨f, h1, gs, h2, rfl⟩ := hf
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp only [Layout.bitsOf, Layout.refsOf, Array.append_assoc, readTys]
    rw [Ty.read_enc ht.1 h1 ok.1]
    simp only
    rw [readTys_bitsOf ht.2 h2 ok.2]
  | [], _ :: _, _, _, hf, _, _, _ => by simp [fields] at hf
  | _ :: _, [], _, _, hf, _, _, _ => by simp [fields] at hf

theorem fields_length : ∀ {ts : List Ty} {vs : List Val} {fs : List Field}, fields ts vs = some fs → vs.length = ts.length
  | [], [], _, _ => rfl
  | t :: ts, v :: vs, fs, h => by
    simp only [fields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, h2, _⟩ := h
    simp [fields_length h2]
  | [], _ :: _, _, h => by simp [fields] at h
  | _ :: _, [], _, h => by simp [fields] at h

theorem Part.read_of_reads {p : Part} {c : Cell} {vs : List Val} (hp : p.tys.all Ty.fine = true) (h : p.Reads c vs) : p.read c = some vs := by
  obtain ⟨fs, h1, h2⟩ := h
  unfold Part.read
  cases he : p.exact with
  | true =>
    rw [he, if_pos rfl] at h2
    obtain ⟨h3, h4, h5, h6⟩ := h2
    have := readTys_bitsOf hp h1 h4 #[] #[]
    rw [Array.append_empty, Array.append_empty] at this
    rw [h3, h5, h6, this]
    simp
  | false =>
    rw [he] at h2
    obtain ⟨h3, h4, b, r, h5, h6⟩ := h2
    rw [h3, h5, h6, readTys_bitsOf hp h1 h4]
    simp

theorem readParts_of_reads {data : Cell} {all : List Val} : ∀ {s : Shape} {acc vs : List Val}, s.fine acc.length = true →
    all = acc ++ vs → readsFrom data all s vs → readParts data s acc = some all
  | [], acc, vs, _, he, h => by
    have h : vs = [] := h
    subst h
    simp [readParts, he]
  | p :: ps, acc, vs, hs, he, h => by
    obtain ⟨⟨c, h1, h2⟩, h3⟩ := h
    simp only [Shape.fine, Bool.and_eq_true] at hs
    have hc : cellOf data acc p.slot = some c := by
      rw [← h1]
      cases hi : p.slot with
      | none => rfl
      | some i =>
        have h4 : i < acc.length := by simpa [hi] using hs.1.2
        simp only [cellOf, he, List.getElem?_append_left h4]
    have hl : (vs.take p.tys.length).length = p.tys.length := by
      obtain ⟨_, h5, _⟩ := h2
      exact fields_length h5
    simp only [readParts, hc, Part.read_of_reads hs.1.1 h2]
    refine readParts_of_reads (vs := vs.drop p.tys.length) ?_ ?_ h3
    · rw [List.length_append, hl]; exact hs.2
    · rw [he, List.append_assoc, List.take_append_drop]

/-- **The values of the fields are the ones read**: there are no others. -/
theorem Shape.read_of_reads {s : Shape} {data : Cell} {vs : List Val} (hs : s.fine 0 = true) (h : s.Reads data vs) : s.read data = some vs :=
  readParts_of_reads (acc := []) hs rfl h

/-! ## The conditions -/

deriving instance DecidableEq for Addr
deriving instance DecidableEq for Val

/-- There is a `SETCODE` among the actions of the list, of its first `n`. -/
def hasSetCode : Nat → Cell → Bool
  | 0, _ => false
  | n + 1, c => if c.bits.isEmpty && c.refs.isEmpty then false else
      match Tx.parseOutAction c with
      | some (.setCode _) => true
      | _ => hasSetCode n c.refs[0]!

/-- How many actions the list has, of the first `n`. -/
def listLength : Nat → Cell → Nat
  | 0, _ => 0
  | n + 1, c => if c.bits.isEmpty && c.refs.isEmpty then 0 else listLength n c.refs[0]! + 1

/-- The `i`-th action sends a message. -/
def sendsAt (acts : Cell) (i : Nat) : Bool :=
  ((List.range (i + 1)).all fun j => !((Tx.actionNode acts j).bits.size == 0 && (Tx.actionNode acts j).refs.size == 0)) &&
    (match Tx.parseOutAction (Tx.actionNode acts i) with | some (.sendMsg _ _) => true | _ => false)

/-- The actions that send, of those the list has. -/
def sending (acts : Cell) : List Nat := (List.range (listLength 256 acts)).filter (sendsAt acts)

/-- The keys of the dictionary in a field, of so many bits: those to look at. -/
def Ctx.keys (x : Ctx) (new : Bool) (d bits : Nat) : List BitString :=
  match x.val new d with
  | .dict r => ((Tx.dictEntries r bits).getD #[]).toList.map (·.1)
  | _ => []

/-- What a condition says of a transaction with these messages. -/
def Cond.eval (x : Ctx) (outs : List Tx.OutMsg) (o : Tx.OutMsg) : Cond → Bool
  | .tru => true
  | .eq a b => a.eval x o == b.eval x o
  | .le a b => a.eval x o ≤ b.eval x o
  | .adrEq a b => a.eval x o == b.eval x o
  | .sender a => x.e.kind = .internal ∧ x.e.sender = a.eval x o
  | .external => x.e.kind = .external
  | .internal => x.e.kind = .internal
  | .tickTock => x.e.kind = .tick ∨ x.e.kind = .tock
  | .message op => x.e.kind = .internal ∧ x.e.bounced = false ∧ x.e.body.bitPos + 32 ≤ x.e.body.cell.bits.size ∧
      x.e.body.readBits 32 = natToBits op 32
  | .bounced => x.e.kind = .internal ∧ x.e.bounced = true
  | .signed key sig => (x.e.kind = .external ∨ x.e.kind = .internal) ∧
      chkSignU x.e.gv (cellHash (sig.cell x.e.body)) (key.eval x o) (sig.bits x.e.body) = true
  | .same i => x.val true i = x.val false i
  | .sameData => x.new = x.old
  | .present new d key => (x.record new d (key.eval x o)).isSome
  | .othersSame d bits keys =>
    let ks := keys.map (·.eval x o)
    (x.keys false d bits ++ x.keys true d bits).all fun k => k.size ≠ bits ∨ k ∈ ks ∨ x.record true d k = x.record false d k
  | .sends => !outs.isEmpty
  | .quiet => outs.isEmpty
  | .once => (sending x.acts).length ≤ 1
  | .everySent c => outs.all fun o => c.eval x outs o
  | .outBounce => o.bounce
  | .outExternal => o.external
  | .outOp op => decide (outStarts o op)
  | .installs => hasSetCode 256 x.acts
  | .not c => !c.eval x outs o
  | .and a b => a.eval x outs o && b.eval x outs o
  | .or a b => a.eval x outs o || b.eval x outs o

/-- Where a condition may stand. `says`: in what a rule says, where only `false` decides; else in what it takes for granted, where only `true` does. -/
def Cond.okFor (says : Bool) : Cond → Bool
  | .sends | .installs => !says
  | .quiet | .once | .othersSame .. => says
  | .everySent c => says && c.okFor says
  | .not c => c.okFor (!says)
  | .and a b | .or a b => a.okFor says && b.okFor says
  | _ => true

theorem installs_of_hasSetCode : ∀ (n i : Nat) (c5 : Cell), (∀ j < i, ¬Tx.Terminal (Tx.actionNode c5 j)) →
    (∀ j < i, ∀ c, Tx.parseOutAction (Tx.actionNode c5 j) ≠ some (.setCode c)) →
    hasSetCode n (Tx.actionNode c5 i) = true → ∃ c, Tx.Installs c5 c
  | 0, _, _, _, _, h => by simp [hasSetCode] at h
  | n + 1, i, c5, hi, hn, h => by
    unfold hasSetCode at h
    split at h
    · cases h
    · rename_i ht
      have hi' : ∀ j ≤ i, ¬Tx.Terminal (Tx.actionNode c5 j) := by
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact hi j hj
        · intro ⟨h1, h2⟩
          exact ht (by simp [Array.isEmpty, h1, h2])
      split at h
      · rename_i c hc
        exact ⟨c, i, hi', hc, hn⟩
      · rename_i hne
        refine installs_of_hasSetCode n (i + 1) c5 (fun j hj => hi' j (by omega)) (fun j hj c => ?_) h
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
        · exact hn j hj c
        · exact hne c

theorem sendAt_of_sendsAt {acts : Cell} {i : Nat} (h : sendsAt acts i = true) : Tx.SendAt acts i := by
  simp only [sendsAt, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨fun j hj ht => ?_, ?_⟩
  · have := h.1 j (by omega)
    simp [ht.1, ht.2] at this
  · have h2 := h.2
    split at h2
    · rename_i m msg he
      exact ⟨m, msg, he⟩
    · cases h2

theorem not_oneSend {acts : Cell} (h : ¬(sending acts).length ≤ 1) : ¬Tx.OneSend acts := by
  intro h1
  have hn : (sending acts).Nodup := List.Pairwise.filter _ List.nodup_range
  match hl : sending acts with
  | [] | [_] => simp [hl] at h
  | a :: b :: t =>
    rw [hl] at hn
    have ha : a ∈ sending acts := by simp [hl]
    have hb : b ∈ sending acts := by simp [hl]
    have := h1 a b (sendAt_of_sendsAt (List.mem_filter.mp ha).2) (sendAt_of_sendsAt (List.mem_filter.mp hb).2)
    simp [this] at hn

/-- **What `eval` decides**, for messages that are sent: `false` where a rule says something is a proof that it is not so, `true`
where it takes something for granted that it is. -/
theorem Cond.eval_sound {x : Ctx} {outs : List Tx.OutMsg} (hs : ∀ o ∈ outs, Tx.Sent x.e x.acts o) :
    ∀ (c : Cond) (o : Tx.OutMsg), (c.okFor true = true → c.eval x outs o = false → ¬c.Holds x o) ∧
      (c.okFor false = true → c.eval x outs o = true → c.Holds x o)
  | .tru, _ => ⟨by simp [eval], fun _ _ => trivial⟩
  | .eq a b, _ | .le a b, _ | .adrEq a b, _ | .sender a, _ | .external, _ | .internal, _ | .tickTock, _ | .message _, _ | .bounced, _
  | .signed .., _ | .same _, _ | .sameData, _ | .present .., _ | .outOp _, _ => by simp [eval, Holds]
  | .outBounce, o => by simp [eval, Holds]
  | .outExternal, o => by simp [eval, Holds]
  | .othersSame d bits keys, o => by
    refine ⟨fun _ h h' => ?_, by simp [okFor]⟩
    simp only [eval, List.all_eq_false] at h
    obtain ⟨k, _, h⟩ := h
    apply h
    simp only [decide_eq_true_eq]
    by_cases h1 : k.size = bits
    · by_cases h2 : k ∈ keys.map (·.eval x o)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h' k h1 h2))
    · exact Or.inl h1
  | .sends, o => by
    refine ⟨by simp [okFor], fun _ h => ?_⟩
    cases outs with
    | nil => simp [eval] at h
    | cons a l => exact ⟨a, hs a (by simp)⟩
  | .quiet, o => by
    refine ⟨fun _ h h' => ?_, by simp [okFor]⟩
    cases outs with
    | nil => simp [eval] at h
    | cons a l => exact h' a (hs a (by simp))
  | .once, o => ⟨fun _ h => not_oneSend (by simpa [eval] using h), by simp [okFor]⟩
  | .everySent c, o => by
    refine ⟨fun hk h h' => ?_, by simp [okFor]⟩
    simp only [okFor, Bool.true_and] at hk
    simp only [eval, List.all_eq_false] at h
    obtain ⟨a, ha, h⟩ := h
    exact ((eval_sound hs c a).1 hk (by simpa using h)) (h' a (hs a ha))
  | .installs, o => ⟨by simp [okFor], fun _ h => installs_of_hasSetCode 256 0 x.acts (by simp) (by simp) h⟩
  | .not c, o => by
    have ih := eval_sound hs c o
    constructor
    · intro hk h h'
      exact h' (ih.2 (by simpa [okFor] using hk) (by simpa [eval] using h))
    · intro hk h
      exact ih.1 (by simpa [okFor] using hk) (by simpa [eval] using h)
  | .and a b, o => by
    have ha := eval_sound hs a o
    have hb := eval_sound hs b o
    constructor
    · intro hk h h'
      simp only [okFor, Bool.and_eq_true] at hk
      simp only [eval, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · exact ha.1 hk.1 h h'.1
      · exact hb.1 hk.2 h h'.2
    · intro hk h
      simp only [okFor, Bool.and_eq_true] at hk
      simp only [eval, Bool.and_eq_true] at h
      exact ⟨ha.2 hk.1 h.1, hb.2 hk.2 h.2⟩
  | .or a b, o => by
    have ha := eval_sound hs a o
    have hb := eval_sound hs b o
    constructor
    · intro hk h h'
      simp only [okFor, Bool.and_eq_true] at hk
      simp only [eval, Bool.or_eq_false_iff] at h
      rcases h' with h' | h'
      · exact ha.1 hk.1 h.1 h'
      · exact hb.1 hk.2 h.2 h'
    · intro hk h
      simp only [okFor, Bool.and_eq_true] at hk
      simp only [eval, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl (ha.2 hk.1 h)
      · exact Or.inr (hb.2 hk.2 h)

/-! ## The rules -/

/-- The rule is one `check` can decide: its shape can be read, each condition stands where it may. -/
def Rule.ok (r : Rule) : Bool := r.shape.fine 0 && r.assumed.okFor false && r.premise.okFor false && r.concl.okFor true

/-- What is taken for granted is true of the transaction. -/
def Rule.speaks (r : Rule) (e : Tx.Env) (old new acts : Cell) (outs : List Tx.OutMsg) : Bool :=
  match r.shape.read old, r.shape.read new with
  | some olds, some news => r.assumed.eval ⟨e, old, new, acts, olds, news⟩ outs noMsg && r.premise.eval ⟨e, old, new, acts, olds, news⟩ outs noMsg
  | _, _ => false

/-- What the rule says of a transaction with these messages. -/
def Rule.check (r : Rule) (e : Tx.Env) (old new acts : Cell) (outs : List Tx.OutMsg) : Bool :=
  match r.shape.read old, r.shape.read new with
  | some olds, some news => !(r.assumed.eval ⟨e, old, new, acts, olds, news⟩ outs noMsg && r.premise.eval ⟨e, old, new, acts, olds, news⟩ outs noMsg) ||
      r.concl.eval ⟨e, old, new, acts, olds, news⟩ outs noMsg
  | _, _ => false

/-- **A rule `check` says is broken is broken**: the transaction, with messages it sends, is one it is false of. -/
theorem Rule.not_holds_of_check {r : Rule} {e : Tx.Env} {old new acts : Cell} {outs : List Tx.OutMsg} (hr : r.ok = true)
    (hs : ∀ o ∈ outs, Tx.Sent e acts o) (h : r.check e old new acts outs = false) : ¬r.Holds e old new acts := by
  rintro ⟨olds, news, h1, h2, h3⟩
  simp only [Rule.ok, Bool.and_eq_true] at hr
  simp only [Rule.check, Shape.read_of_reads hr.1.1.1 h1, Shape.read_of_reads hr.1.1.1 h2, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true] at h
  have hx := @Cond.eval_sound ⟨e, old, new, acts, olds, news⟩ outs hs
  exact (hx r.concl noMsg).1 hr.2 h.2 (h3 ((hx r.assumed noMsg).2 hr.1.1.2 h.1.1) ((hx r.premise noMsg).2 hr.1.2 h.1.2))

/-- What is always true of the data is true of these, as far as they can be read. -/
def Always.check (a : Always) (data : Cell) : Bool :=
  match a.shape.read data with
  | some vs => a.cond.eval ⟨default, data, data, Cell.empty, vs, vs⟩ [] noMsg
  | none => false

theorem Always.not_holds_of_check {a : Always} {data : Cell} (ha : (a.shape.fine 0 && a.cond.okFor true) = true) (h : a.check data = false) :
    ¬a.Holds data := by
  rintro ⟨vs, h1, h2⟩
  simp only [Bool.and_eq_true] at ha
  simp only [Always.check, Shape.read_of_reads ha.1 h1] at h
  exact (Cond.eval_sound (x := ⟨default, data, data, Cell.empty, vs, vs⟩) (outs := []) (by simp) a.cond noMsg).1 ha.2 h h2

end TvmLean.Pipe

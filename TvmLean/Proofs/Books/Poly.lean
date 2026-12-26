/-!
# Polynomials with integer coefficients, for the kernel to check a certificate

The accounting of a contract comes down to inequalities between polynomials: what a rounded division gives is an integer `q` with `q * c ≤ a * b`.
A certificate that some facts `0 ≤ e₁, 0 ≤ e₂, ...` are contradictory is a sum of products of them, with positive coefficients, that is a negative
number as a polynomial. How it was found does not matter (TvmLean/Proofs/Books/Search.lean): `refuted` says that such a sum refutes the facts, and
the kernel computes the sum.
-/

namespace TvmLean.Books.Poly

/-- A term over the atoms `ρ 0, ρ 1, ...`. -/
inductive E where
  | atom (i : Nat)
  | num (z : Int)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | neg (a : E)
  deriving Repr, Inhabited

def E.val (ρ : Nat → Int) : E → Int
  | .atom i => ρ i
  | .num z => z
  | .add a b => a.val ρ + b.val ρ
  | .sub a b => a.val ρ - b.val ρ
  | .mul a b => a.val ρ * b.val ρ
  | .neg a => -a.val ρ

/-- A product of atoms, in the order of their numbers. -/
abbrev Mono := List Nat
abbrev P := List (Mono × Int)

def Mono.val (ρ : Nat → Int) : Mono → Int
  | [] => 1
  | i :: m => ρ i * Mono.val ρ m

def P.val (ρ : Nat → Int) : P → Int
  | [] => 0
  | (m, c) :: p => c * m.val ρ + P.val ρ p

def Mono.same : Mono → Mono → Bool
  | [], [] => true
  | i :: m, j :: n => i.beq j && Mono.same m n
  | _, _ => false

def Mono.less : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: m, j :: n => i.blt j || (i.beq j && Mono.less m n)

def Mono.insert (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: m => if i.ble j then i :: j :: m else j :: Mono.insert i m

def Mono.mul : Mono → Mono → Mono
  | [], n => n
  | i :: m, n => Mono.insert i (Mono.mul m n)

def isZero : Int → Bool
  | .ofNat n => n.beq 0
  | .negSucc _ => false

def P.addTerm (m : Mono) (c : Int) : P → P
  | [] => [(m, c)]
  | (n, d) :: p => match Mono.same m n with
    | true => match isZero (c + d) with
      | true => p
      | false => (n, c + d) :: p
    | false => match Mono.less m n with
      | true => (m, c) :: (n, d) :: p
      | false => (n, d) :: P.addTerm m c p

def P.add : P → P → P
  | [], q => q
  | (m, c) :: p, q => P.addTerm m c (P.add p q)

def P.mulTerm (m : Mono) (c : Int) : P → P
  | [] => []
  | (n, d) :: p => P.addTerm (Mono.mul m n) (c * d) (P.mulTerm m c p)

def P.mul : P → P → P
  | [], _ => []
  | (m, c) :: p, q => P.add (P.mulTerm m c q) (P.mul p q)

def E.poly : E → P
  | .atom i => [([i], 1)]
  | .num z => match isZero z with
    | true => []
    | false => [([], z)]
  | .add a b => P.add a.poly b.poly
  | .sub a b => P.add a.poly (P.mulTerm [] (-1) b.poly)
  | .mul a b => P.mul a.poly b.poly
  | .neg a => P.mulTerm [] (-1) a.poly

section

variable {ρ : Nat → Int}

theorem Mono.same_eq {m n : Mono} (h : Mono.same m n = true) : m = n := by
  induction m generalizing n with
  | nil => cases n with | nil => rfl | cons => simp [Mono.same] at h
  | cons i m ih => cases n with
    | nil => simp [Mono.same] at h
    | cons j n =>
      simp only [Mono.same, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

theorem Mono.insert_val (i : Nat) (m : Mono) : Mono.val ρ (Mono.insert i m) = ρ i * Mono.val ρ m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold Mono.insert
    split
    · rfl
    · simp only [Mono.val, ih]; exact Int.mul_left_comm ..

theorem Mono.mul_val (m n : Mono) : Mono.val ρ (Mono.mul m n) = Mono.val ρ m * Mono.val ρ n := by
  induction m with
  | nil => simp [Mono.mul, Mono.val]
  | cons i m ih => simp only [Mono.mul, Mono.insert_val, ih, Mono.val, Int.mul_assoc]

theorem isZero_eq {z : Int} (h : isZero z = true) : z = 0 := by
  cases z with
  | ofNat n => simp only [isZero] at h; rw [Nat.eq_of_beq_eq_true h]; rfl
  | negSucc => simp [isZero] at h

theorem P.addTerm_val (m : Mono) (c : Int) (p : P) : P.val ρ (P.addTerm m c p) = c * Mono.val ρ m + P.val ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨n, d⟩ := t
    unfold P.addTerm
    split
    · rename_i h
      rw [Mono.same_eq h]
      split
      · rename_i h0
        simp only [P.val, ← Int.add_assoc, ← Int.add_mul, isZero_eq h0, Int.zero_mul, Int.zero_add]
      · simp only [P.val, ← Int.add_assoc, ← Int.add_mul]
    · split
      · rfl
      · simp only [P.val, ih]; exact Int.add_left_comm ..

theorem P.add_val (p q : P) : P.val ρ (P.add p q) = P.val ρ p + P.val ρ q := by
  induction p with
  | nil => simp [P.add, P.val]
  | cons t p ih => obtain ⟨m, c⟩ := t; simp only [P.add, P.addTerm_val, ih, P.val, Int.add_assoc]

theorem P.mulTerm_val (m : Mono) (c : Int) (p : P) : P.val ρ (P.mulTerm m c p) = c * Mono.val ρ m * P.val ρ p := by
  induction p with
  | nil => simp [P.mulTerm, P.val]
  | cons t p ih =>
    obtain ⟨n, d⟩ := t
    simp only [P.mulTerm, P.addTerm_val, ih, P.val, Mono.mul_val, Int.mul_add]
    congr 1
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm d]

theorem P.mul_val (p q : P) : P.val ρ (P.mul p q) = P.val ρ p * P.val ρ q := by
  induction p with
  | nil => simp [P.mul, P.val]
  | cons t p ih => obtain ⟨m, c⟩ := t; simp only [P.mul, P.add_val, P.mulTerm_val, ih, P.val, Int.add_mul]

theorem E.poly_val (a : E) : P.val ρ a.poly = a.val ρ := by
  induction a with
  | atom i => simp [E.poly, P.val, Mono.val, E.val]
  | num z =>
    unfold E.poly
    split
    · rename_i h; simp [P.val, E.val, isZero_eq h]
    · simp [P.val, Mono.val, E.val]
  | add a b ha hb => simp only [E.poly, P.add_val, ha, hb, E.val]
  | sub a b ha hb =>
    simp only [E.poly, P.add_val, P.mulTerm_val, ha, hb, E.val, Mono.val, Int.mul_one, Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg]
  | mul a b ha hb => simp only [E.poly, P.mul_val, ha, hb, E.val]
  | neg a ha => simp only [E.poly, P.mulTerm_val, ha, E.val, Mono.val, Int.mul_one, Int.neg_mul, Int.one_mul]

end

/-- All facts hold: `0 ≤ e` of each. -/
def Facts (ρ : Nat → Int) : List E → Prop
  | [] => True
  | e :: l => 0 ≤ e.val ρ ∧ Facts ρ l

/-- The product of the facts of these numbers. -/
def product (ps : List P) : List Nat → P
  | [] => [([], 1)]
  | i :: l => P.mul (ps.getD i []) (product ps l)

/-- The sum of the products, each with its coefficient. -/
def total (ps : List P) : List (Nat × List Nat) → P
  | [] => []
  | (c, l) :: r => P.add (P.mulTerm [] (Int.ofNat c) (product ps l)) (total ps r)

/-- The sum is a negative number. -/
def negative : P → Bool
  | [([], .negSucc _)] => true
  | _ => false

def check (es : List E) (cert : List (Nat × List Nat)) : Bool := negative (total (es.map E.poly) cert)

theorem getD_nonneg {ρ : Nat → Int} : {es : List E} → (h : Facts ρ es) → (i : Nat) → 0 ≤ P.val ρ ((es.map E.poly).getD i [])
  | [], _, i => by simp [P.val]
  | e :: es, h, 0 => by simpa [E.poly_val] using h.1
  | e :: es, h, i + 1 => by simpa using getD_nonneg h.2 i

theorem product_nonneg {ρ : Nat → Int} {es : List E} (h : Facts ρ es) (l : List Nat) : 0 ≤ P.val ρ (product (es.map E.poly) l) := by
  induction l with
  | nil => simp [product, P.val, Mono.val]
  | cons i l ih => rw [product, P.mul_val]; exact Int.mul_nonneg (getD_nonneg h i) ih

theorem total_nonneg {ρ : Nat → Int} {es : List E} (h : Facts ρ es) (cert : List (Nat × List Nat)) :
    0 ≤ P.val ρ (total (es.map E.poly) cert) := by
  induction cert with
  | nil => simp [total, P.val]
  | cons t cert ih =>
    obtain ⟨c, l⟩ := t
    rw [total, P.add_val, P.mulTerm_val]
    refine Int.add_nonneg (Int.mul_nonneg ?_ (product_nonneg h l)) ih
    simp only [Mono.val, Int.mul_one]
    exact Int.natCast_nonneg c

/-- **A certificate refutes the facts.** -/
theorem refuted {es : List E} (cert : List (Nat × List Nat)) (hc : check es cert = true) (ρ : Nat → Int) (h : Facts ρ es) : False := by
  have h1 := total_nonneg h cert
  unfold check at hc
  unfold negative at hc
  split at hc
  · rename_i k he
    rw [he] at h1
    simp only [P.val, Mono.val, Int.mul_one, Int.add_zero] at h1
    exact absurd h1 (by simp)
  · cases hc

/-- The atoms by their list. -/
def atoms (l : List Int) (i : Nat) : Int := l.getD i 0

end TvmLean.Books.Poly

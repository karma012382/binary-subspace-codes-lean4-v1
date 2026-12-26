import SubspaceBounds.Arithmetic

set_option genInjectivity false
set_option genCtorIdx false
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SubspaceBounds.Linear
open SubspaceBounds.Arithmetic

class LinOrd (R : Type) [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] : Prop where
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_le_one : (0 : R) ≤ 1
  not_one_le_zero : ¬ ((1 : R) ≤ 0)
  nonneg_of_pos_mul : ∀ a b : R, ¬ (a ≤ 0) → 0 ≤ a * b → 0 ≤ b

theorem int_nonneg_of_pos_mul (a b : Int) (ha : ¬ (a ≤ 0)) (h : 0 ≤ a * b) : 0 ≤ b := by
  have hpos : 0 < a := zlt_of_not_le ha
  have h1 : a * 0 ≤ a * b := by rw [Int.mul_zero]; exact h
  exact zle_of_mul_le_mul_left hpos h1

instance : LinOrd Int where
  le_refl := zle_refl
  le_trans := fun _ _ _ h1 h2 => zle_trans h1 h2
  le_total := zle_total
  add_le_add_left := fun _ _ c h => zadd_le_add (zle_refl c) h
  mul_nonneg := fun _ _ ha hb => zmul_nonneg ha hb
  zero_le_one := zzero_le_one
  not_one_le_zero := fun h => zlt_irrefl 0 h
  nonneg_of_pos_mul := int_nonneg_of_pos_mul

section Order
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] [CRing R] [LinOrd R]

theorem rle_refl (a : R) : a ≤ a := LinOrd.le_refl a
theorem rle_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := LinOrd.le_trans a b c h1 h2
theorem radd_le_add_left {a b : R} (c : R) (h : a ≤ b) : c + a ≤ c + b := LinOrd.add_le_add_left a b c h
theorem radd_le_add_right {a b : R} (c : R) (h : a ≤ b) : a + c ≤ b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact radd_le_add_left c h
theorem radd_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  rle_trans (radd_le_add_right c h1) (radd_le_add_left b h2)
theorem rle_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := radd_le_add_left a h
  have e1 : a + 0 = a := by sbRing
  have e2 : a + (b - a) = b := by sbRing
  rw [e1, e2] at h1; exact h1

theorem rsub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := radd_le_add_left (-a) h
  have e1 : -a + a = 0 := by sbRing
  have e2 : -a + b = b - a := by sbRing
  rw [e1, e2] at h1; exact h1

theorem rmul_le_mul_left {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply rle_of_sub_nonneg
  have e : c * b - c * a = c * (b - a) := by sbRing
  rw [e]; exact LinOrd.mul_nonneg c (b - a) hc (rsub_nonneg_of_le h)

theorem rmul_nonpos {a b : R} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := rmul_le_mul_left ha hb
  have e : a * 0 = 0 := by sbRing
  rw [e] at h; exact h

theorem radd_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := radd_le_add ha hb
  have e : (0 : R) + 0 = 0 := by sbRing
  rw [e] at h; exact h

theorem radd_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h := radd_le_add ha hb
  have e : (0 : R) + 0 = 0 := by sbRing
  rw [e] at h; exact h

theorem nc_nonneg (n : Nat) : (0 : R) ≤ nc n := by
  induction n with
  | zero => exact rle_refl 0
  | succ n ih =>
    have e : (nc (n+1) : R) = nc n + 1 := CRing.nat_succ n
    rw [e]; exact radd_nonneg ih LinOrd.zero_le_one

theorem zc_one : (zc 1 : R) = 1 := rfl

theorem zc_nonneg {a : Int} (h : 0 ≤ a) : (0 : R) ≤ zc a := by
  obtain ⟨n, hn⟩ := (znn_iff a).1 h
  rw [hn]; exact nc_nonneg n

theorem zc_sub (a b : Int) : (zc (a - b) : R) = zc a - zc b := by
  have e : a - b = a + -b := rfl
  rw [e, zc_add, zc_neg, CRing.sub_eq]

theorem zc_mono {a b : Int} (h : a ≤ b) : (zc a : R) ≤ zc b := by
  apply rle_of_sub_nonneg
  rw [← zc_sub]; exact zc_nonneg (zsub_nonneg h)

theorem zc_nonpos {a : Int} (h : a ≤ 0) : (zc a : R) ≤ 0 := zc_mono h

end Order

theorem zc_int : ∀ a : Int, (zc a : Int) = a
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem band_left {p q : Bool} (h : (p && q) = true) : p = true := by
  cases p with
  | false => exact h
  | true => rfl

theorem band_right {p q : Bool} (h : (p && q) = true) : q = true := by
  cases p with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem dec_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

noncomputable def dotR {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R] :
    List Int → List R → R
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, x :: xs => zc a * x + dotR as xs

def vadd : List Int → List Int → List Int
  | [], v => v
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: vadd as bs

def smulL (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: smulL c as

def allNN : List Int → Bool
  | [] => true
  | a :: as => decide (0 ≤ a) && allNN as

def allNP : List Int → Bool
  | [] => true
  | a :: as => decide (a ≤ 0) && allNP as

def vleB : List Int → List Int → Bool
  | [], w => allNN w
  | a :: as, [] => allNP (a :: as)
  | a :: as, b :: bs => decide (a ≤ b) && vleB as bs

section Vec
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] [CRing R] [LinOrd R]

def NonNeg : List R → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ NonNeg xs

theorem dotR_nil (x : List R) : dotR [] x = 0 := rfl
theorem dotR_vadd : ∀ (u v : List Int) (x : List R), dotR (vadd u v) x = dotR u x + dotR v x
  | [], v, x => by
    show dotR v x = 0 + dotR v x
    rw [CRing.zero_add]
  | a :: as, [], x => by
    show dotR (a :: as) x = dotR (a :: as) x + dotR [] x
    rw [dotR_nil, radd_zero]
  | a :: as, b :: bs, [] => by
    show (0 : R) = 0 + 0
    rw [radd_zero]
  | a :: as, b :: bs, x :: xs => by
    show zc (a + b) * x + dotR (vadd as bs) xs = (zc a * x + dotR as xs) + (zc b * x + dotR bs xs)
    rw [dotR_vadd as bs xs, zc_add]; sbRing

theorem dotR_smul (c : Int) : ∀ (u : List Int) (x : List R), dotR (smulL c u) x = zc c * dotR u x
  | [], x => by
    show (0 : R) = zc c * 0
    rw [rmul_zero]
  | a :: as, [] => by
    show (0 : R) = zc c * 0
    rw [rmul_zero]
  | a :: as, x :: xs => by
    show zc (c * a) * x + dotR (smulL c as) xs = zc c * (zc a * x + dotR as xs)
    rw [dotR_smul c as xs, zc_mul]; sbRing

theorem dot_nonneg_of_allNN : ∀ (w : List Int) (x : List R), allNN w = true → NonNeg x → 0 ≤ dotR w x
  | [], _, _, _ => rle_refl _
  | _ :: _, [], _, _ => rle_refl _
  | b :: bs, x :: xs, h, hx => by
    have h' : (decide (0 ≤ b) && allNN bs) = true := h
    show 0 ≤ zc b * x + dotR bs xs
    exact radd_nonneg (LinOrd.mul_nonneg _ _ (zc_nonneg (dec_true (band_left h'))) hx.1)
      (dot_nonneg_of_allNN bs xs (band_right h') hx.2)

theorem dot_nonpos_of_allNP : ∀ (u : List Int) (x : List R), allNP u = true → NonNeg x → dotR u x ≤ 0
  | [], _, _, _ => rle_refl _
  | _ :: _, [], _, _ => rle_refl _
  | a :: as, x :: xs, h, hx => by
    have h' : (decide (a ≤ 0) && allNP as) = true := h
    show zc a * x + dotR as xs ≤ 0
    have h1 : zc a * x ≤ 0 := by
      rw [CRing.mul_comm]; exact rmul_nonpos hx.1 (zc_nonpos (dec_true (band_left h')))
    exact radd_nonpos h1 (dot_nonpos_of_allNP as xs (band_right h') hx.2)

theorem dot_mono : ∀ (u w : List Int) (x : List R), vleB u w = true → NonNeg x → dotR u x ≤ dotR w x
  | [], w, x, h, hx => by
    show (0 : R) ≤ dotR w x
    exact dot_nonneg_of_allNN w x h hx
  | a :: as, [], x, h, hx => by
    show dotR (a :: as) x ≤ 0
    cases x with
    | nil => exact rle_refl _
    | cons x0 xs => exact dot_nonpos_of_allNP (a :: as) (x0 :: xs) h hx
  | a :: as, b :: bs, [], _, _ => rle_refl _
  | a :: as, b :: bs, x :: xs, h, hx => by
    have h' : (decide (a ≤ b) && vleB as bs) = true := h
    have hab : a ≤ b := dec_true (band_left h')
    have ih := dot_mono as bs xs (band_right h') hx.2
    show zc a * x + dotR as xs ≤ zc b * x + dotR bs xs
    refine radd_le_add ?_ ih
    rw [CRing.mul_comm (zc a), CRing.mul_comm (zc b)]
    exact rmul_le_mul_left hx.1 (zc_mono hab)

theorem allNN_head {a : Int} {as : List Int} (h : allNN (a :: as) = true) : 0 ≤ a := dec_true (band_left h)
theorem allNN_tail {a : Int} {as : List Int} (h : allNN (a :: as) = true) : allNN as = true := band_right h

end Vec

abbrev Sys := List (List Int × Int)

def Sat {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] [CRing R] : Sys → List R → Prop
  | [], _ => True
  | (a, c) :: S, x => dotR a x ≤ zc c ∧ Sat S x

def combo : List Int → Sys → List Int
  | [], _ => []
  | _ :: _, [] => []
  | y :: ys, (a, _) :: S => vadd (smulL y a) (combo ys S)

def rhsSum : List Int → Sys → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | y :: ys, (_, c) :: S => y * c + rhsSum ys S

section L1
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] [CRing R] [LinOrd R]

theorem combo_le : ∀ (y : List Int) (S : Sys) (x : List R), allNN y = true → Sat S x →
    dotR (combo y S) x ≤ zc (rhsSum y S)
  | [], S, x, _, _ => by
    cases S with
    | nil => exact rle_refl _
    | cons r S => exact rle_refl _
  | _ :: _, [], _, _, _ => rle_refl _
  | y :: ys, (a, c) :: S, x, hy, hS => by
    show dotR (vadd (smulL y a) (combo ys S)) x ≤ zc (y * c + rhsSum ys S)
    rw [dotR_vadd, dotR_smul, zc_add, zc_mul]
    exact radd_le_add (rmul_le_mul_left (zc_nonneg (allNN_head hy)) hS.1)
      (combo_le ys S x (allNN_tail hy) hS.2)

end L1
def checkFarkasInfeasibleBool (S : Sys) (y : List Int) : Bool :=
  allNN y && vleB [] (combo y S) && decide (rhsSum y S < 0)

section L1b
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [LE R] [CRing R] [LinOrd R]
theorem farkas_infeasible_sound {S : Sys} {y : List Int} (h : checkFarkasInfeasibleBool S y = true) :
    ¬ ∃ x : List R, NonNeg x ∧ Sat S x := by
  intro ⟨x, hx, hS⟩
  have h12 := band_left h
  have hneg : rhsSum y S + 1 ≤ 0 := dec_true (band_right h)
  have h1 := dot_mono [] (combo y S) x (band_right h12) hx
  rw [dotR_nil] at h1
  have h2 := rle_trans h1 (combo_le y S x (band_left h12) hS)
  have h3 : (zc (rhsSum y S + 1) : R) ≤ 0 := zc_nonpos hneg
  rw [zc_add, zc_one] at h3
  have h4 := radd_le_add_right (1 : R) h2
  have e : (0 : R) + 1 = 1 := by sbRing
  rw [e] at h4
  exact LinOrd.not_one_le_zero (rle_trans h4 h3)
end L1b

theorem length_take_le {X' : Type} : ∀ (n : Nat) (l : List X'), n ≤ l.length → (l.take n).length = n := by
  intro n
  induction n with
  | zero => intro l _; cases l <;> rfl
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact absurd h (Nat.not_succ_le_zero n)
    | cons a l =>
      show (l.take n).length + 1 = n + 1
      rw [ih l (Nat.le_of_succ_le_succ h)]

end SubspaceBounds.Linear

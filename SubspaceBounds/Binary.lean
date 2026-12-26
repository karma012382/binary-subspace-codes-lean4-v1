import SubspaceBounds.Certificates

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace SubspaceBounds.Binary
open SubspaceBounds.Certificates SubspaceBounds.Arithmetic SubspaceBounds.Linear
local instance (ρ : List Int) : Reify ρ (10 : Int) (.num 10) ρ := reifyNum ρ 10
local instance (ρ : List Int) : Reify ρ (12 : Int) (.num 12) ρ := reifyNum ρ 12
local instance (ρ : List Int) : Reify ρ (14 : Int) (.num 14) ρ := reifyNum ρ 14
local instance (ρ : List Int) : Reify ρ (15 : Int) (.num 15) ρ := reifyNum ρ 15
local instance (ρ : List Int) : Reify ρ (24 : Int) (.num 24) ρ := reifyNum ρ 24
local instance (ρ : List Int) : Reify ρ (25 : Int) (.num 25) ρ := reifyNum ρ 25
local instance (ρ : List Int) : Reify ρ (27 : Int) (.num 27) ρ := reifyNum ρ 27
local instance (ρ : List Int) : Reify ρ (32 : Int) (.num 32) ρ := reifyNum ρ 32
local instance (ρ : List Int) : Reify ρ (42 : Int) (.num 42) ρ := reifyNum ρ 42
local instance (ρ : List Int) : Reify ρ (54 : Int) (.num 54) ρ := reifyNum ρ 54
local instance (ρ : List Int) : Reify ρ (64 : Int) (.num 64) ρ := reifyNum ρ 64
local instance (ρ : List Int) : Reify ρ (73 : Int) (.num 73) ρ := reifyNum ρ 73
local instance (ρ : List Int) : Reify ρ (81 : Int) (.num 81) ρ := reifyNum ρ 81
local instance (ρ : List Int) : Reify ρ (162 : Int) (.num 162) ρ := reifyNum ρ 162
local instance (ρ : List Int) : Reify ρ (252 : Int) (.num 252) ρ := reifyNum ρ 252
local instance (ρ : List Int) : Reify ρ (511 : Int) (.num 511) ρ := reifyNum ρ 511
local instance (ρ : List Int) : Reify ρ (1022 : Int) (.num 1022) ρ := reifyNum ρ 1022
local instance (ρ : List Int) : Reify ρ (1023 : Int) (.num 1023) ρ := reifyNum ρ 1023
local instance (ρ : List Int) : Reify ρ (1024 : Int) (.num 1024) ρ := reifyNum ρ 1024
local instance (ρ : List Int) : Reify ρ (1512 : Int) (.num 1512) ρ := reifyNum ρ 1512
local instance (ρ : List Int) : Reify ρ (1620 : Int) (.num 1620) ρ := reifyNum ρ 1620
local instance (ρ : List Int) : Reify ρ (3240 : Int) (.num 3240) ρ := reifyNum ρ 3240

local instance (ρ : List Int) : Reify ρ (50 : Int) (.num 50) ρ := reifyNum ρ 50
local instance (ρ : List Int) : Reify ρ (276 : Int) (.num 276) ρ := reifyNum ρ 276
local instance (ρ : List Int) : Reify ρ (256 : Int) (.num 256) ρ := reifyNum ρ 256
local instance (ρ : List Int) : Reify ρ (126 : Int) (.num 126) ρ := reifyNum ρ 126
variable {X Y : Type}
def s : List X → (X → Int) → Int
  | [], _ => 0
  | x::l, f => f x + s l f

theorem cong (l : List X) {f g : X → Int} (h : ∀ x, f x = g x) : s l f = s l g := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold s; rw [h,ih]

theorem mono (l : List X) {f g : X → Int} (h : ∀ x, f x ≤ g x) : s l f ≤ s l g := by
  induction l with
  | nil => exact zle_refl _
  | cons x l ih => exact zadd_le_add (h x) ih

theorem sc (l : List X) (a : Int) : s l (fun _ => a) = (l.length : Int)*a := by
  induction l with
  | nil => change (0 : Int) = 0*a; sbRing
  | cons x l ih =>
    change a + s l _ = ((l.length : Int)+1)*a
    rw [ih]; sbRing

theorem sa (l : List X) (f g : X → Int) :
    s l (fun x => f x + g x) = s l f + s l g := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold s; rw [ih]; sbRing

theorem ss (l : List X) (f g : X → Int) :
    s l (fun x => f x - g x) = s l f - s l g := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold s; rw [ih]; sbRing

theorem sm (l : List X) (a : Int) (f : X → Int) :
    s l (fun x => a * f x) = a * s l f := by
  induction l with
  | nil => exact (Int.mul_zero a).symm
  | cons x l ih => unfold s; rw [ih]; sbRing

theorem swap (l : List X) (r : List Y) (f : X → Y → Int) :
    s l (fun x => s r (f x)) = s r (fun y => s l (fun x => f x y)) := by
  induction l with
  | nil => change 0 = s r (fun _ => 0); rw [sc,Int.mul_zero]
  | cons x l ih => change s r (f x) + s l _ = s r (fun y => f x y + s l (fun z => f z y)); rw [ih,sa]

theorem nn (l : List X) {f : X → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ s l f := by
  have e := mono l (f := fun _ => 0) h
  rw [sc,Int.mul_zero] at e
  exact e

structure Space (P : Type) (n : Nat) where
  ps : List P
  all : ∀ p, p ∈ ps
  size : (ps.length : Int) = pts n
  eq : P → P → Int
  diag : ∀ p, eq p p = 1
  off : ∀ p q, p ≠ q → eq p q = 0
  dec : ∀ p q : P, p = q ∨ p ≠ q
  pick : ∀ p (f : P → Int), s ps (fun q => eq p q * f q) = f p
  third : P → P → P
  fix : ∀ p, third p p = p
  different : ∀ p q, p ≠ q → p ≠ third p q
  perm : ∀ p (f : P → Int), s ps (fun q => f (third p q)) = s ps f

variable {P : Type} {n k d : Nat} {V : Space P n}

structure Flat (V : Space P n) (k : Nat) where
  u : P → Int
  bit : ∀ p, u p = 0 ∨ u p = 1
  card : s V.ps u = pts k
  closed : ∀ p q, u p = 1 → u (V.third p q) = u q

abbrev Family (V : Space P n) (k : Nat) := List (Flat V k)

def interCap (k d : Nat) : Int :=
  if d = 0 then pts k - 1 else if d ≤ 2*k then pts (k - (d+1)/2) else -1

def Code (C : Family V k) (d : Nat) : Prop :=
  C.Pairwise fun U W => s V.ps (fun p => U.u p * W.u p) ≤ interCap k d
def deg (C : Family V k) (p : P) := s C (fun U => U.u p)
def Cap (C : Family V k) (a : Int) := ∀ p, deg C p ≤ a

theorem total (C : Family V k) : s V.ps (deg C) = pts k * (C.length : Int) := by
  unfold deg
  rw [swap V.ps C (fun p U => U.u p)]
  rw [cong C (g := fun _ => pts k) (fun U => U.card),sc,zmul_comm]

theorem shortening (C : Family V k) {a : Int} (h : Cap C a) :
    pts k * (C.length : Int) ≤ pts n * a := by
  have b := mono V.ps (g := fun _ => a) h
  rw [total,sc,V.size] at b
  exact b

theorem oneRow (a x : Int) : dotR [a] [x] = a*x := by
  change zc a * x + 0 = _
  rw [zc_int,Int.add_zero]

theorem linkShort (C : Family V k) {a b : Int} (h : Cap C a)
    (ex : ¬ possible [shorten n k a b]) : (C.length : Int) ≤ b := by
  cases zle_or_lt (C.length : Int) b with
  | inl e => exact e
  | inr e =>
    apply False.elim
    apply ex
    refine Or.inl ⟨[C.length], ⟨znn_ofNat _, True.intro⟩, ?_, ?_, True.intro⟩
    · rw [oneRow,zc_int]; exact shortening C h
    · rw [oneRow,zc_int]; sbIneq (zadd_one_le_of_lt e)

theorem c12d4k4_bound {A : Space P 12} (C : Family A 4) (_hc : Code C 4)
    (h : Cap C 99716) : (C.length : Int) ≤ 27222468 :=
  linkShort C h c12d4k4_excluded
#print axioms c12d4k4_bound

def Bit (x : Int) := x = 0 ∨ x = 1

theorem bn {x : Int} (h : Bit x) : 0 ≤ x := by
  cases h with
  | inl e => rw [e]; exact zle_refl _
  | inr e => rw [e]; exact zzero_le_one

theorem bprod {x y : Int} (h : Bit x) (g : Bit y) : Bit (x*y) := by
  cases h with
  | inl e => left; rw [e]; sbRing
  | inr e => rw [e,zone_mul]; exact g

theorem sumOne (V : Space P n) (p : P) : s V.ps (V.eq p) = 1 := by
  rw [← V.pick p (fun _ => 1)]
  exact cong _ (fun _ => by sbRing)

theorem atMostOne {f : X → Int} (l : List X) (b : ∀ x, Bit (f x))
    (h : l.Pairwise (fun u v => f u = 1 → f v = 1 → False)) : Bit (s l f) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    cases h with
    | cons hd tl =>
      change Bit (f x + s l f)
      cases b x with
      | inl e => rw [e,zzero_add]; exact ih tl
      | inr e =>
        have aux : ∀ t : List X, (∀ y, y ∈ t → f y = 1 → False) → s t f = 0 := by
          intro t
          induction t with
          | nil => intro; rfl
          | cons y t it =>
            intro g
            have z := (b y).resolve_right (g y (.head _))
            change f y + s t f = 0
            rw [z,zzero_add,it (fun w m => g w (.tail _ m))]
        right
        rw [e,aux l (fun y m => hd y m e),Int.add_zero]

def cov (C : Family V k) (p q : P) := s C (fun U => U.u p * U.u q)
def hole (C : Family V k) (p q : P) := 1 - V.eq p q - cov C p q + V.eq p q * deg C p
def delta (C : Family V k) (a : Int) (p : P) := a - deg C p

theorem covBit (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {p q : P} (ne : p ≠ q) : Bit (cov C p q) := by
  apply atMostOne C (fun U => bprod (U.bit p) (U.bit q))
  apply List.Pairwise.imp _ hc
  intro U W inter hp hq
  have split : ∀ {x y : Int}, Bit x → Bit y → x*y = 1 → x = 1 ∧ y = 1 := by
    intro x y bx by' e
    cases bx with
    | inl z =>
      rw [z,zmul_comm,Int.mul_zero] at e
      exact False.elim (absurd e (by decide +kernel))
    | inr z => rw [z,zone_mul] at e; exact ⟨z,e⟩
  obtain ⟨up,uq⟩ := split (U.bit p) (U.bit q) hp
  obtain ⟨wp,wq⟩ := split (W.bit p) (W.bit q) hq
  have m := mono V.ps (f := fun x => V.eq p x + V.eq q x)
      (g := fun x => U.u x * W.u x) (by
    intro x
    cases V.dec p x with
    | inl e => rw [← e,V.diag,V.off q p (Ne.symm ne),up,wp]; decide +kernel
    | inr pe =>
      rw [V.off p x pe,zzero_add]
      cases V.dec q x with
      | inl e => rw [← e,V.diag,uq,wq]; decide +kernel
      | inr qe => rw [V.off q x qe]; exact bn (bprod (U.bit x) (W.bit x)))
  rw [sa,sumOne,sumOne] at m
  rw [dim] at inter
  exact absurd (zle_trans m inter) (by decide +kernel)

theorem hdiag (C : Family V k) (p : P) : hole C p p = 0 := by
  have e : cov C p p = deg C p := by
    apply cong
    intro U
    cases U.bit p with
    | inl z => rw [z]; rfl
    | inr z => rw [z]; rfl
  unfold hole
  rw [V.diag,e]; sbRing

theorem hbit (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    (p q : P) : Bit (hole C p q) := by
  cases V.dec p q with
  | inl e => rw [e,hdiag]; exact Or.inl rfl
  | inr ne =>
    unfold hole
    rw [V.off p q ne]
    cases covBit C hc dim ne with
    | inl e => right; rw [e]; sbRing
    | inr e => left; rw [e]; sbRing

theorem hsym (C : Family V k) (p q : P) : hole C p q = hole C q p := by
  cases V.dec p q with
  | inl e => rw [e]
  | inr ne =>
    have e : cov C p q = cov C q p := cong _ fun _ => zmul_comm _ _
    unfold hole
    rw [V.off p q ne,V.off q p (Ne.symm ne),e]; sbRing

theorem hthird (C : Family V k) (p q : P) : hole C p (V.third p q) = hole C p q := by
  cases V.dec p q with
  | inl e => rw [← e,V.fix]
  | inr ne =>
    have e : cov C p (V.third p q) = cov C p q := by
      apply cong
      intro U
      cases U.bit p with
      | inl z => rw [z]; sbRing
      | inr z => rw [U.closed p q z]
    unfold hole
    rw [V.off p q ne,V.off p _ (V.different p q ne),e]

theorem hsum (C : Family V k) {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (p : P) :
    s V.ps (hole C p) = (pts k - 1) * delta C a p := by
  have e : s V.ps (cov C p) = pts k * deg C p := by
    unfold cov deg
    rw [swap V.ps C (fun q U => U.u p * U.u q),← sm]
    apply cong
    intro U
    rw [sm,U.card,zmul_comm]
  unfold hole delta
  rw [sa,ss,ss,sc,V.size,sumOne,e,V.pick p (fun _ => deg C p)]
  sbEq fit

theorem ds (C : Family V k) (a : Int) :
    s V.ps (delta C a) = pts n*a - pts k*(C.length : Int) := by
  unfold delta
  rw [ss,sc,V.size,total]

theorem dnn (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (pos : 0 < pts k - 1) (p : P) :
    0 ≤ delta C a p := by
  apply zle_of_mul_le_mul_left pos
  rw [Int.mul_zero,← hsum C fit]
  exact nn _ (fun q => bn (hbit C hc dim p q))

theorem hit (l : List X) (f : X → Int) (b : ∀ y, 0 ≤ f y)
    (x : X) (m : x ∈ l) : f x ≤ s l f := by
  induction m with
  | head => exact zle_add_nonneg (nn _ b)
  | tail y _ ih => exact zle_trans ih (by change _ ≤ f y + _; sbIneq b y)

theorem dne (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (pos : 0 < pts k - 1)
    {p q : P} (h : hole C p q = 1) : 1 ≤ delta C a p := by
  have e := hit V.ps (hole C p) (fun x => bn (hbit C hc dim p x)) q (V.all q)
  rw [h,hsum C fit] at e
  cases zle_or_lt (delta C a p) 0 with
  | inl le =>
    have b := zmul_le_mul_left (zle_of_lt pos) le
    rw [Int.mul_zero] at b
    exact False.elim (zlt_irrefl 0 (zle_trans e b))
  | inr lt => exact lt
#print axioms dne

theorem dmax (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (pos : 0 < pts k - 1) (p : P) :
    pts k * delta C a p ≤ s V.ps (delta C a) := by
  have m := mono V.ps (f := fun q => hole C p q + V.eq p q * delta C a q)
    (g := delta C a) (by
      intro q
      cases V.dec p q with
      | inl e => rw [e,hdiag,V.diag,zzero_add,zone_mul]; exact zle_refl _
      | inr ne =>
        rw [V.off p q ne,zmul_comm 0,Int.mul_zero,Int.add_zero,hsym]
        cases hbit C hc dim q p with
        | inl z => rw [z]; exact dnn C hc dim fit pos q
        | inr z => rw [z]; exact dne C hc dim fit pos z)
  rw [sa,V.pick,hsum C fit] at m
  sbIneq m

def Q (V : Space P n) (f : P → Int) := s V.ps (fun p => f p * f p)
def T (V : Space P n) (f : P → Int) := s V.ps (fun p => s V.ps
    (fun q => f p * f q * (f (V.third p q) - V.eq p q * f p)))

theorem triple (x y z : Int) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x + y + z - 2 ≤ x*y*z := by
  have a : x+y-1 ≤ x*y := by sbIneq zmul_nonneg (zsub_nonneg hx) (zsub_nonneg hy)
  have b : 1 ≤ x*y := zle_trans (by sbIneq zadd_le_add hx hy) a
  sbIneq zadd_le_add a (zmul_nonneg (zsub_nonneg b) (zsub_nonneg hz))

theorem lowerT (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (pos : 0 < pts k - 1) :
    (pts k - 1)*(3*Q V (delta C a) - 2*s V.ps (delta C a)) ≤ T V (delta C a) := by
  let f := delta C a
  let h := hole C
  let g := fun p q => f p * h p q
  have m : s V.ps (fun p => s V.ps (fun q =>
        g p q + g q p + g (V.third p q) p - 2*h p q)) ≤ T V f := by
    apply mono
    intro p
    apply mono
    intro q
    change f p*h p q + f q*h q p + f (V.third p q)*h (V.third p q) p - 2*h p q ≤ _
    unfold h
    rw [hsym C q p,hsym C _ p,hthird]
    cases V.dec p q with
    | inl e =>
      rw [← e,V.fix,V.diag,hdiag]
      apply zle_of_eq; sbRing
    | inr ne =>
      rw [V.off p q ne]
      cases hbit C hc dim p q with
      | inl z =>
        rw [z]
        have nn' := dnn C hc dim fit pos
        sbIneq zmul_nonneg (zmul_nonneg (nn' p) (nn' q)) (nn' (V.third p q))
      | inr z =>
        rw [z]
        have z' := z
        rw [← hthird,hsym] at z'
        rw [hsym] at z
        sbIneq triple (f p) (f q) (f (V.third p q))
          (dne C hc dim fit pos (by rw [hsym]; exact z)) (dne C hc dim fit pos z)
          (dne C hc dim fit pos z')
  have row (p : P) : s V.ps (fun q => g p q + g q p + g (V.third p q) p - 2*h p q) =
      (pts k-1)*(f p*f p) + s V.ps (fun q => g q p) + s V.ps (fun q => g q p)
      - 2*((pts k-1)*f p) := by
    rw [ss,sa,sa,V.perm p (fun q => g q p),sm V.ps 2]
    change s V.ps (fun q => f p * hole C p q) + _ + _ - 2 * s V.ps (hole C p) = _
    rw [sm,hsum C fit]
    unfold f; sbRing
  have col : s V.ps (fun p => s V.ps (fun q => g q p)) = (pts k-1)*Q V f := by
    rw [swap V.ps V.ps (fun p q => g q p)]
    unfold Q
    rw [← sm]
    apply cong
    intro p
    change s V.ps (fun q => f p * hole C p q) = _
    rw [sm,hsum C fit]; unfold f; sbRing
  rw [cong _ row,ss,sa,sa,col,sm,sm,sm] at m
  change (pts k - 1)*(3*Q V f - 2*s V.ps f) ≤ T V f
  unfold Q at *
  sbIneq m

theorem sqfloor (x : Int) (hx : 0 ≤ x) : x ≤ x*x := by
  cases zle_or_lt x 0 with
  | inl h => exact zle_trans h (zsq_nonneg x)
  | inr h => sbIneq zmul_nonneg hx (zsub_nonneg (show 1 ≤ x from h))

theorem caps (C : Family V 4) (hc : Code C 6) (fit : pts n - 1 = (pts 4 - 1)*73)
    (mass : s V.ps (delta C 73) = 54) : 54 ≤ Q V (delta C 73) ∧ Q V (delta C 73) ≤ 162 := by
  have b := dnn C hc rfl fit (by decide +kernel)
  constructor
  · rw [← mass]
    exact mono _ (fun x => sqfloor _ (b x))
  · have u (p : P) : delta C 73 p ≤ 3 := by
      have e := dmax C hc rfl fit (by decide +kernel) p
      rw [mass] at e
      cases zle_or_lt (delta C 73 p) 3 with
      | inl z => exact z
      | inr z => exact False.elim (absurd
          (zle_trans (zmul_le_mul_left (show 0 ≤ pts 4 by decide +kernel) (zadd_one_le_of_lt z)) e)
          (by decide +kernel))
    have m := mono V.ps (fun p => zmul_le_mul_right (b p) (u p))
    rw [sm,mass] at m
    exact m
#print axioms lowerT
#print axioms caps

structure Dual (V : Space P n) where
  fs : List (P → Int)
  pos : 0 < (fs.length : Int)
  sign : ∀ w, w ∈ fs → ∀ p, w p = 1 ∨ w p = -1
  mul : ∀ w, w ∈ fs → ∀ p q, p ≠ q → w p * w q = w (V.third p q)
  bal : ∀ p, s fs (fun w => w p) = 0

theorem cm (l : List X) {f g : X → Int} (h : ∀ x, x ∈ l → f x = g x) :
    s l f = s l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x + s l f = g x + s l g
    rw [h x (.head _),ih (fun y m => h y (.tail _ m))]

theorem nm (l : List X) {f : X → Int} (h : ∀ x, x ∈ l → 0 ≤ f x) :
    0 ≤ s l f := by
  induction l with
  | nil => exact zle_refl _
  | cons x l ih => exact znn_add (h x (.head _)) (ih (fun y m => h y (.tail _ m)))

theorem casesSign (l : List P) (u w : P → Int)
    (b : ∀ p, Bit (u p)) (t : ∀ p, w p = 1 ∨ w p = -1) :
    (∀ p, p ∈ l → u p * w p = u p) ∨ ∃ p, u p = 1 ∧ w p = -1 := by
  induction l with
  | nil => left; intro p m; cases m
  | cons x l ih =>
    cases ih with
    | inr h => exact Or.inr h
    | inl h =>
      have aux : u x * w x = u x → ∀ p, p ∈ x::l → u p * w p = u p := by
        intro z p m
        cases m with
        | head => exact z
        | tail _ m => exact h p m
      cases b x with
      | inl z => left; apply aux; rw [z]; sbRing
      | inr z =>
        cases t x with
        | inl e => left; apply aux; rw [e]; sbRing
        | inr e => exact Or.inr ⟨x,z,e⟩

def F (V : Space P n) (u w : P → Int) := s V.ps (fun p => u p * w p)

theorem spectrum (D : Dual V) (w : P → Int) (m : w ∈ D.fs) (u : P → Int)
    (b : ∀ p, Bit (u p)) (cl : ∀ p q, u p = 1 → u (V.third p q) = u q) :
    F V u w = s V.ps u ∨ F V u w = -1 := by
  cases casesSign V.ps u w b (D.sign w m) with
  | inl h => exact Or.inl (cm _ h)
  | inr h =>
    obtain ⟨p,hp,hw⟩ := h
    have e : s V.ps (fun q => u q*w q + u (V.third p q)*w (V.third p q)) =
        s V.ps (fun q => (-2)*V.eq p q) := by
      apply cong
      intro q
      cases V.dec p q with
      | inl z => rw [← z,V.fix,V.diag,hp,hw]; rfl
      | inr z => rw [cl p q hp,← D.mul w m p q z,hw,V.off p q z]; sbRing
    rw [sa,V.perm p (fun q => u q*w q),sm,sumOne] at e
    right
    apply zle_antisymm
    · apply zle_of_mul_le_mul_left (show (0:Int) < 2 by decide +kernel)
      unfold F; sbIneq zle_of_eq e
    · apply zle_of_mul_le_mul_left (show (0:Int) < 2 by decide +kernel)
      unfold F; sbIneq zle_of_eq e.symm

theorem divSum (l : List X) (f : X → Int) (c r : Int)
    (h : ∀ x, ∃ j : Int, f x = c - r*j) :
    ∃ j : Int, s l f = (l.length : Int)*c - r*j := by
  induction l with
  | nil => exact ⟨0, by change (0:Int) = 0*c-r*0; sbRing⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := h x
    refine ⟨j+i,?_⟩
    change f x + s l f = ((l.length : Int)+1)*c - _
    rw [hi,hj]; sbRing

theorem divF (C : Family V k) (D : Dual V) (w : P → Int) (m : w ∈ D.fs)
    (a r b : Int) (kr : pts k + 1 = r) (nr : pts n + 1 = r*b) :
    ∃ j : Int, F V (delta C a) w = s V.ps (delta C a) - r*j := by
  have e : ∃ j : Int, s V.ps w = pts n - r*j := by
    have t := spectrum D w m (fun _ => 1) (fun _ => Or.inr rfl) (fun _ _ _ => rfl)
    have z : F V (fun _ => 1) w = s V.ps w := cong _ (fun _ => zone_mul _)
    rw [z,sc,V.size] at t
    cases t with
    | inl h => exact ⟨0,by rw [h]; sbRing⟩
    | inr h => exact ⟨b,by rw [h,← nr]; sbRing⟩
  have h := divSum C (fun U => F V U.u w) (pts k) r (by
    intro U
    cases spectrum D w m U.u U.bit U.closed with
    | inl h => exact ⟨0,by rw [h,U.card]; sbRing⟩
    | inr h => exact ⟨1,by rw [h,← kr]; sbRing⟩)
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := h
  refine ⟨a*i-j,?_⟩
  have z : F V (delta C a) w = a*s V.ps w - s C (fun U => F V U.u w) := by
    unfold F
    rw [swap C V.ps (fun U p => U.u p * w p),← sm,← ss]
    apply cong
    intro p
    unfold delta deg
    have e' : s C (fun U => U.u p * w p) = w p * s C (fun U => U.u p) := by
      rw [← sm]; exact cong _ (fun U => zmul_comm _ _)
    rw [e']; sbRing
  rw [z,hi,hj,ds]; sbRing

theorem weighted (l : List X) (r : List Y) (a : X → Int) (b : Y → Int)
    (w : X → Y → Int) :
    s r (fun y => s l (fun x => a x * w x y) * b y) =
    s l (fun x => a x * s r (fun y => w x y * b y)) := by
  have e : ∀ y, s l (fun x => a x * w x y) * b y =
      s l (fun x => a x * (w x y * b y)) := by
    intro y
    rw [zmul_comm,← sm]
    apply cong; intro x; sbRing
  rw [cong r e,swap r l (fun y x => a x * (w x y * b y))]
  exact cong _ (fun _ => sm _ _ _)

theorem meanF (D : Dual V) (u : P → Int) : s D.fs (F V u) = 0 := by
  unfold F
  rw [swap D.fs V.ps (fun w p => u p * w p)]
  have z : ∀ p, s D.fs (fun w => u p*w p) = 0 := by
    intro p; rw [sm,D.bal,Int.mul_zero]
  rw [cong V.ps z,sc,Int.mul_zero]

theorem orth (D : Dual V) (p q : P) :
    s D.fs (fun w => w p*w q) = V.eq q p * (D.fs.length : Int) := by
  cases V.dec q p with
  | inl e =>
    rw [e,V.diag]
    have z : ∀ w, w ∈ D.fs → w p*w p = 1 := by
      intro w m
      cases D.sign w m p with
      | inl a => rw [a]; rfl
      | inr a => rw [a]; rfl
    rw [cm _ z,sc]; sbRing
  | inr ne =>
    rw [cm _ (fun w m => D.mul w m p q (Ne.symm ne)),D.bal,V.off q p ne]; sbRing

theorem inversion (D : Dual V) (u : P → Int) (p : P) :
    s D.fs (fun w => F V u w * w p) = (D.fs.length : Int) * u p := by
  unfold F
  rw [weighted V.ps D.fs u (fun w => w p) (fun x w => w x)]
  rw [← V.pick p u,← sm]
  apply cong
  intro q
  rw [orth]; sbRing

theorem square (D : Dual V) (u : P → Int) :
    s D.fs (fun w => F V u w * F V u w) = (D.fs.length : Int)*Q V u := by
  change s D.fs (fun w => s V.ps (fun x => u x * w x) * F V u w) = _
  rw [weighted V.ps D.fs u (F V u) (fun x w => w x)]
  unfold Q
  rw [← sm]
  apply cong; intro p
  rw [cong D.fs (fun w => zmul_comm (w p) (F V u w)),inversion]; sbRing

theorem twisted (D : Dual V) (u : P → Int) (p q : P) :
    s D.fs (fun w => w q * (w p * F V u w)) =
    (D.fs.length : Int) * (u (V.third p q) - V.eq p q*u p) := by
  cases V.dec p q with
  | inl e =>
    rw [← e,V.fix,V.diag]
    have z : ∀ w, w ∈ D.fs → w p*(w p*F V u w) = F V u w := by
      intro w m
      cases D.sign w m p with
      | inl a => rw [a]; sbRing
      | inr a => rw [a]; sbRing
    rw [cm _ z,meanF]; sbRing
  | inr ne =>
    have z : ∀ w, w ∈ D.fs → w q*(w p*F V u w) = F V u w * w (V.third p q) := by
      intro w m
      rw [← D.mul w m p q ne]; sbRing
    rw [cm _ z,inversion,V.off p q ne]; sbRing

theorem cubicMoment (D : Dual V) (u : P → Int) :
    s D.fs (fun w => F V u w * (F V u w * F V u w)) = (D.fs.length : Int)*T V u := by
  change s D.fs (fun w => s V.ps (fun x => u x * w x) * (F V u w * F V u w)) = _
  rw [weighted V.ps D.fs u (fun w => F V u w * F V u w) (fun x w => w x)]
  unfold T
  rw [← sm]
  apply cong; intro p
  have e : ∀ w : P → Int, w p * (F V u w * F V u w) =
      s V.ps (fun x => u x * w x) * (w p * F V u w) := by
    intro w; unfold F; sbRing
  rw [cong D.fs e,weighted V.ps D.fs u (fun w => w p * F V u w) (fun x w => w x),← sm,← sm]
  apply cong; intro q
  rw [twisted]; sbRing

theorem gap (j : Int) : 0 ≤ (j-3)*(j-4) := by
  cases zle_or_lt j 3 with
  | inl z => sbIneq zmul_nonneg (zsub_nonneg z) (zsub_nonneg (zle_trans z (show (3:Int) ≤ 4 by decide +kernel)))
  | inr z => sbIneq zmul_nonneg (zsub_nonneg (zle_of_lt z)) (zsub_nonneg (show 4 ≤ j from z))

theorem cubicPoly (x j : Int) (h : x = 54-16*j) (le : x ≤ 54) :
    0 ≤ 50*(x*x) + 276*x - 3240 - x*(x*x) := by
  rw [h] at le ⊢
  sbIneq zmul_nonneg (zsub_nonneg le)
    (zmul_nonneg (show (0:Int) ≤ 256 by decide +kernel) (gap j))

theorem upperT (D : Dual V) (u : P → Int) (b : ∀ p, 0 ≤ u p)
    (mass : s V.ps u = 54) (dv : ∀ w, w ∈ D.fs → ∃ j : Int, F V u w = 54-16*j) :
    T V u ≤ 50*Q V u - 3240 := by
  have e : ∀ w, w ∈ D.fs → 0 ≤ 50*(F V u w * F V u w) + 276*F V u w -
      3240 - F V u w*(F V u w * F V u w) := by
    intro w m
    obtain ⟨j,hj⟩ := dv w m
    apply cubicPoly _ j hj
    rw [← mass]
    apply mono; intro p
    cases D.sign w m p with
    | inl z => rw [z]; apply zle_of_eq; sbRing
    | inr z => rw [z]; sbIneq zadd_le_add (b p) (b p)
  have h := nm D.fs e
  rw [ss,ss,sa,sm,sm,sc,square,meanF,cubicMoment] at h
  apply zle_of_mul_le_mul_left D.pos
  sbIneq h
#print axioms upperT

theorem twoRow (a b x y : Int) : dotR [a,b] [x,y] = a*x + b*y := by
  change zc a * x + (zc b * y + 0) = _
  rw [zc_int,zc_int,Int.add_zero]

theorem cubicLink (q t : Int) (lo : 54 ≤ q) (hi : q ≤ 162)
    (lt' : 14*(3*q - 2*54) ≤ t) (ut : t ≤ 50*q - 3240) :
    possible c10d6k4 := by
  let l := 7*q-252
  have lnn : 0 ≤ l := by
    unfold l
    sbIneq zadd_le_add (zmul_le_mul_left (show (0:Int) ≤ 7 by decide +kernel) lo)
      (show (0:Int) ≤ 126 by decide +kernel)
  refine Or.inl ⟨[q,l], ⟨zle_trans (by decide +kernel) lo,lnn,True.intro⟩, ?_, ?_, ?_, True.intro⟩
  · rw [twoRow,zc_int]; change 1*q+0*l ≤ 162; sbIneq hi
  · rw [twoRow,zc_int]; change 7*q+(-1)*l ≤ 252; unfold l; apply zle_of_eq; sbRing
  · rw [twoRow,zc_int]
    change (-25)*q+3*l ≤ -1620
    unfold l
    apply zle_of_mul_le_mul_left (show (0:Int) < 2 by decide +kernel)
    sbIneq zle_trans lt' ut

theorem rows10 {A : Space P 10} (D : Dual A) (C : Family A 4) (hc : Code C 6)
    (sz : C.length = 4975) : possible c10d6k4 := by
  have fit : pts 10 - 1 = (pts 4 - 1)*73 := by decide +kernel
  have mass : s A.ps (delta C 73) = 54 := by rw [ds,sz]; decide +kernel
  have b := caps C hc fit mass
  have h := lowerT C hc rfl fit (by decide +kernel)
  rw [mass] at h
  apply cubicLink _ _ b.1 b.2 h
  apply upperT D _ (dnn C hc rfl fit (by decide +kernel)) mass
  intro w m
  rw [← mass]
  exact divF C D w m 73 16 64 rfl rfl

theorem c10d6k4_bound {A : Space P 10} (D : Dual A) (C : Family A 4) (hc : Code C 6) :
    C.length ≤ 4974 := by
  apply Nat.le_of_not_lt
  intro h
  exact c10d6k4_excluded (rows10 D (C.take 4975) (List.Pairwise.take hc) (length_take_le 4975 C h))
#print axioms c10d6k4_bound

theorem mapSum (l : List X) (f : X → Y) (g : Y → Int) :
    s (l.map f) g = s l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (g (f x) + ·) ih

theorem sumApp (l r : List X) (f : X → Int) :
    s (l ++ r) f = s l f + s r f := by
  induction l with
  | nil => exact (zzero_add _).symm
  | cons x l ih =>
    change f x + s (l ++ r) f = f x + s l f + _
    rw [ih,zadd_assoc]

theorem imageMem {l : List X} {x : X} (f : X → Y) (m : x ∈ l) : f x ∈ l.map f := by
  induction m with
  | head => exact .head _
  | tail y _ ih => exact .tail _ ih

theorem preimageMem {l : List X} {y : Y} (f : X → Y) (m : y ∈ l.map f) :
    ∃ x, x ∈ l ∧ y = f x := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    change y ∈ f x :: l.map f at m
    cases m with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ m => obtain ⟨a,h,e⟩ := ih m; exact ⟨a,.tail _ h,e⟩

structure Bin where
  X : Type
  z : X
  xs : List X
  order : Int
  size : (xs.length : Int) = order
  positive : 0 < order
  de : DecidableEq X
  add : X → X → X
  chi : X → X → Int
  self : ∀ p, add p p = z
  zero : ∀ p, add p z = p
  cancel : ∀ p q, add p q = z → p = q
  unique : ∀ p q, p = add p q → q = z
  perm : ∀ p (f : X → Int), s xs (fun q => f (add p q)) = s xs f
  pick : ∀ p (f : X → Int), s xs (fun q => @ite Int (p=q) (de p q) (f q) 0) = f p
  sign : ∀ p q, chi p q = 1 ∨ chi p q = -1
  triv : ∀ p, chi z p = 1
  sym : ∀ p q, chi p q = chi q p
  mul : ∀ w p q, chi w p * chi w q = chi w (add p q)
  bal : ∀ p, p ≠ z → s xs (fun w => chi w p) = 0

def base : Bin where
  X := Unit
  z := ()
  xs := [()]
  order := 1
  size := rfl
  positive := by decide +kernel
  de := inferInstance
  add := fun _ _ => ()
  chi := fun _ _ => 1
  self := fun _ => rfl
  zero := fun _ => rfl
  cancel := fun _ _ _ => rfl
  unique := fun _ _ _ => rfl
  perm := fun _ _ => rfl
  pick := by intro p f; cases p; exact Int.add_zero _
  sign := fun _ _ => Or.inl rfl
  triv := fun _ => rfl
  sym := fun _ _ => rfl
  mul := fun _ _ _ => rfl
  bal := fun _ h => False.elim (h rfl)

def extendList (l : List X) := l.map (fun x => (false,x)) ++ l.map (fun x => (true,x))
def phase (b c : Bool) : Int := if b && c then -1 else 1

theorem stepSum (l : List X) (f : Bool × X → Int) :
    s (extendList l) f = s l (fun x => f (false,x)) + s l (fun x => f (true,x)) := by
  unfold extendList; rw [sumApp,mapSum,mapSum]

theorem stepPick (B : Bin) [DecidableEq B.X] (p : Bool × B.X) (f : Bool × B.X → Int) :
    s (extendList B.xs) (fun q => if p=q then f q else 0) = f p := by
  have aux (a b : Bool) (x : B.X) :
      s B.xs (fun y => if (a,x)=(b,y) then f (b,y) else 0) =
        if a=b then f (b,x) else 0 := by
    by_cases h : a=b
    · subst b
      rw [ite_eq_left rfl,← B.pick x (fun y => f (a,y))]
      apply cong; intro y
      cases B.de x y with
      | isTrue e => subst y; rw [ite_eq_left rfl,ite_eq_left rfl]
      | isFalse e => rw [ite_eq_right (fun he => e (congrArg Prod.snd he)),ite_eq_right e]
    · rw [ite_eq_right h]
      have t (y : B.X) : (if (a,x)=(b,y) then f (b,y) else 0) = 0 :=
        ite_eq_right (fun e => h (congrArg Prod.fst e))
      rw [cong _ t,sc,Int.mul_zero]
  obtain ⟨a,x⟩ := p
  rw [stepSum,aux,aux]
  cases a
  · exact Int.add_zero _
  · exact zzero_add _

def step (B : Bin) : Bin :=
  letI := B.de
  { X := Bool × B.X
    z := (false,B.z)
    xs := extendList B.xs
    order := B.order + B.order
    size := by
      have h := stepSum B.xs (fun _ => 1)
      rw [sc,sc,B.size] at h
      sbEq h
    positive := by sbIneq zadd_le_add B.positive (zle_of_lt B.positive)
    de := inferInstance
    add := fun p q => (p.1 ^^ q.1,B.add p.2 q.2)
    chi := fun p q => phase p.1 q.1 * B.chi p.2 q.2
    self := by rintro ⟨a,p⟩; change ((a ^^ a),B.add p p) = _; rw [B.self]; cases a <;> rfl
    zero := by
      rintro ⟨a,p⟩
      change (a ^^ false,B.add p B.z) = _
      rw [B.zero]; cases a <;> rfl
    cancel := by
      rintro ⟨a,p⟩ ⟨b,q⟩ h
      have e := B.cancel p q (congrArg Prod.snd h)
      have t : (a ^^ b) = false := congrArg Prod.fst h
      subst q; cases a <;> cases b <;> first | rfl | cases t
    unique := by
      rintro ⟨a,p⟩ ⟨b,q⟩ h
      have e := B.unique p q (congrArg Prod.snd h)
      have t : a = (a ^^ b) := congrArg Prod.fst h
      rw [e]; cases a <;> cases b <;> first | rfl | cases t
    perm := by
      rintro ⟨a,p⟩ f
      rw [stepSum,stepSum]
      have e (b : Bool) := B.perm p (fun x => f (b,x))
      cases a
      · exact congr (congrArg HAdd.hAdd (e false)) (e true)
      · rw [zadd_comm]; exact congr (congrArg HAdd.hAdd (e false)) (e true)
    pick := stepPick B
    sign := by
      rintro ⟨a,p⟩ ⟨b,q⟩
      change phase a b * B.chi p q = 1 ∨ phase a b * B.chi p q = -1
      cases B.sign p q with
      | inl h => rw [h]; cases a <;> cases b <;> decide +kernel
      | inr h => rw [h]; cases a <;> cases b <;> decide +kernel
    triv := by intro p; rw [B.triv]; rfl
    sym := by
      rintro ⟨a,p⟩ ⟨b,q⟩
      rw [B.sym]; cases a <;> cases b <;> rfl
    mul := by
      rintro ⟨a,w⟩ ⟨b,p⟩ ⟨c,q⟩
      change phase a b * B.chi w p * (phase a c * B.chi w q) =
        phase a (b ^^ c) * B.chi w (B.add p q)
      have e : phase a (b ^^ c) = phase a b * phase a c := by cases a <;> cases b <;> cases c <;> rfl
      rw [e,← B.mul]; sbRing
    bal := by
      rintro ⟨a,p⟩ h
      rw [stepSum]
      change s B.xs (fun x => phase false a * B.chi x p) + s B.xs (fun x => phase true a * B.chi x p) = 0
      rw [sm,sm]
      cases a
      · rw [B.bal p (fun e => h (congrArg (fun x => (false,x)) e))]; sbRing
      · change 1 * _ + (-1)*_ = (0:Int); sbRing }

def cube : Nat → Bin
  | 0 => base
  | n+1 => step (cube n)
#print axioms cube

namespace Bin
variable (B : Bin)
abbrev Pt := {p : B.X // p ≠ B.z}
instance : DecidableEq B.X := B.de

theorem every (x : B.X) : x ∈ B.xs := by
  have aux (l : List B.X) : x ∈ l ∨ s l (fun y => if x=y then (1:Int) else 0) = 0 := by
    induction l with
    | nil => exact Or.inr rfl
    | cons y l ih =>
      by_cases h : x=y
      · subst y; exact Or.inl (.head _)
      cases ih with
      | inl m => exact Or.inl (.tail _ m)
      | inr e =>
        right
        change (if x=y then (1:Int) else 0) + s l _ = 0
        rw [ite_eq_right h,e]; rfl
  cases aux B.xs with
  | inl m => exact m
  | inr e =>
    rw [B.pick x (fun _ => 1)] at e
    exact False.elim (absurd e (by decide +kernel))

def cut : List B.X → List B.Pt
  | [] => []
  | p::l => if h : p=B.z then cut l else ⟨p,h⟩ :: cut l

theorem inCut (x : B.Pt) : x ∈ B.cut B.xs := by
  have aux (l : List B.X) (m : x.val ∈ l) : x ∈ B.cut l := by
    induction m with
    | head => rw [cut,dite_eq_right x.property]; exact .head _
    | tail y _ ih =>
      rw [cut]
      by_cases h : y=B.z
      · rw [dite_eq_left h]; exact ih
      · rw [dite_eq_right h]; exact .tail _ ih
  exact aux _ (B.every _)

theorem splitSum (f : B.X → Int) :
    s B.xs f = f B.z + s (B.cut B.xs) (fun p => f p.val) := by
  have aux (l : List B.X) : s l f = s l (fun p => if B.z=p then f p else 0) +
      s (B.cut l) (fun p => f p.val) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change f p + s l f = ((if B.z=p then f p else 0) + s l _) + s (B.cut (p::l)) _
      rw [cut,ih]
      by_cases h : p=B.z
      · rw [dite_eq_left h,ite_eq_left h.symm]; sbRing
      · rw [dite_eq_right h,ite_eq_right (Ne.symm h)]
        rw [show s (⟨p,h⟩ :: B.cut l) (fun q : B.Pt => f q.val) =
               f p + s (B.cut l) (fun q => f q.val) from rfl]
        sbRing
  rw [aux,B.pick]

def extF (f : B.Pt → Int) (a : Int) (x : B.X) := if h : x=B.z then a else f ⟨x,h⟩
theorem atZ (f : B.Pt → Int) (a : Int) : B.extF f a B.z = a := by
  unfold extF; rw [dite_eq_left rfl]
theorem atP (f : B.Pt → Int) (a : Int) (p : B.Pt) : B.extF f a p.val = f p := by
  unfold extF; rw [dite_eq_right p.property]

def plus (p q : B.Pt) : B.Pt :=
  if h : p=q then p else ⟨B.add p.val q.val,fun e => h (Subtype.ext (B.cancel _ _ e))⟩

theorem addOff (p q : B.Pt) (h : p ≠ q) : (B.plus p q).val = B.add p.val q.val := by
  unfold plus; rw [dite_eq_right h]

def project (n : Nat) (sz : B.order = pts n + 1) : Space B.Pt n where
  ps := B.cut B.xs
  all := B.inCut
  size := by
    have h := B.splitSum (fun _ => 1)
    rw [sc,sc,B.size,sz] at h
    sbEq h.symm
  eq := fun p q => if p=q then 1 else 0
  diag := fun _ => ite_eq_left rfl
  off := fun _ _ e => ite_eq_right e
  dec := fun p q => Decidable.em (p=q)
  pick := by
    intro p f
    have e := B.pick p.val (B.extF f 0)
    rw [B.splitSum,ite_eq_right p.property,zzero_add,B.atP] at e
    refine Eq.trans (cong _ ?_) e
    intro q
    rw [B.atP]
    by_cases h : p=q
    · subst q; rw [ite_eq_left rfl,ite_eq_left rfl,zone_mul]
    · rw [ite_eq_right h,ite_eq_right (fun g => h (Subtype.ext g))]; sbRing
  third := B.plus
  fix := by intro p; unfold plus; rw [dite_eq_left rfl]
  different := by
    intro p q ne e
    have h := congrArg Subtype.val e
    rw [B.addOff p q ne] at h
    exact q.property (B.unique _ _ h)
  perm := by
    intro p f
    have e := B.perm p.val (B.extF f (f p))
    rw [B.splitSum,B.splitSum (B.extF _ _),B.zero,B.atP,B.atZ] at e
    have a (q : B.Pt) : B.extF f (f p) (B.add p.val q.val) = f (B.plus p q) := by
      by_cases h : p=q
      · subst q; rw [B.self,B.atZ]; unfold plus; rw [dite_eq_left rfl]
      · rw [← B.addOff p q h,B.atP]
    rw [cong _ a,cong _ (B.atP f (f p))] at e
    sbEq e

def forms (n : Nat) (sz : B.order = pts n + 1) : Dual (B.project n sz) where
  fs := B.xs.map (fun x p => B.chi x p.val)
  pos := by
    have h := mapSum B.xs (fun x (p : B.Pt) => B.chi x p.val) (fun _ => 1)
    rw [sc,sc,B.size] at h
    have e : ((B.xs.map (fun x (p : B.Pt) => B.chi x p.val)).length : Int) = B.order := by sbEq h
    rw [e]; exact B.positive
  sign := by
    intro w m p
    obtain ⟨x,_,rfl⟩ := preimageMem _ m
    exact B.sign x p.val
  mul := by
    intro w m p q h
    obtain ⟨x,_,rfl⟩ := preimageMem _ m
    change B.chi x p.val * B.chi x q.val = B.chi x (B.plus p q).val
    rw [B.mul,B.addOff p q h]
  bal := by intro p; rw [mapSum]; exact B.bal _ p.property

end Bin
structure Rich {P : Type} {n : Nat} {V : Space P n} (D : Dual V) : Prop where
  one : ∃ w, w ∈ D.fs ∧ ∀ p, w p = 1
  prod : ∀ w, w ∈ D.fs → ∀ v, v ∈ D.fs → ∃ t, t ∈ D.fs ∧ ∀ p, t p = w p * v p

theorem richCube (B : Bin) (sz : B.order = pts n + 1) : Rich (B.forms n sz) := by
  let f := fun x (p : B.Pt) => B.chi x p.val
  constructor
  · exact ⟨f B.z,imageMem f (B.every _),fun p => B.triv p.val⟩
  · intro w hw v hv
    obtain ⟨x,_,rfl⟩ := preimageMem f hw
    obtain ⟨y,_,rfl⟩ := preimageMem f hv
    refine ⟨f (B.add x y),imageMem f (B.every _),?_⟩
    intro p
    unfold f
    rw [B.sym (B.add x y),← B.mul,B.sym p.val x,B.sym p.val y]

variable {D : Dual V}

theorem anyNeg {X : Type} (l : List X) (f : X → Int) (e : s l f = 0)
    (x : X) (m : x ∈ l) (h : 0 < f x) : ∃ y, y ∈ l ∧ f y < 0 := by
  have t (r : List X) : (∀ a, a ∈ r → 0 ≤ f a) ∨ ∃ a, a ∈ r ∧ f a < 0 := by
    induction r with
    | nil => left; intro a g; cases g
    | cons a r ih =>
      cases zle_or_lt 0 (f a) with
      | inr z => exact Or.inr ⟨a,.head _,z⟩
      | inl z =>
        cases ih with
        | inr z' => obtain ⟨b,g,u⟩ := z'; exact Or.inr ⟨b,.tail _ g,u⟩
        | inl z' =>
          left; intro b g
          cases g with
          | head => exact z
          | tail _ g => exact z' b g
  cases t l with
  | inr z => exact z
  | inl z =>
    have b : f x ≤ s l f := by
      clear e
      induction m with
      | head => exact zle_add_nonneg (nm _ (fun a ma => z a (.tail _ ma)))
      | tail y _ ih =>
        exact zle_trans (ih (fun a ma => z a (.tail _ ma))) (by
          change _ ≤ f y + _
          sbIneq z y (.head _))
    rw [e] at b
    exact False.elim (znot_lt_of_le b h)

def Div (D : Dual V) (u : P → Int) (r : Int) :=
    ∀ w, w ∈ D.fs → ∃ j : Int, F V u w = s V.ps u - (2*r)*j

theorem twice {a b : Int} (e : 2*a = 2*b) : a=b :=
  zle_antisymm (zle_of_mul_le_mul_left (by decide +kernel) (zle_of_eq e))
    (zle_of_mul_le_mul_left (by decide +kernel) (zle_of_eq e.symm))

theorem descend (R : Rich D) {u : P → Int} {r : Int} (hn : ∀ p, 0 ≤ u p)
    (dv : Div D u (2*r)) (pos : 0 < s V.ps u) :
    ∃ v : P → Int, (∀ p, 0 ≤ v p) ∧ Div D v r ∧ 2*s V.ps v < s V.ps u ∧
      ∃ j : Int, s V.ps v = s V.ps u - (2*r)*j := by
  obtain ⟨o,mo,ho⟩ := R.one
  have eo : F V u o = s V.ps u := by
    apply cong; intro p; rw [ho]; sbRing
  obtain ⟨w,m,h⟩ := anyNeg _ _ (meanF D u) o mo (by rw [eo]; exact pos)
  obtain ⟨j,hj⟩ := dv w m
  let v := fun p => if w p = 1 then u p else 0
  have ev (p : P) : 2*v p = u p + u p*w p := by
    unfold v
    cases D.sign w m p with
    | inl g => rw [ite_eq_left g,g]; sbRing
    | inr g => rw [g,ite_eq_right (by decide +kernel)]; sbRing
  have et : 2*s V.ps v = s V.ps u + F V u w := by
    unfold F; rw [← sm,cong _ ev,sa]
  have mass : s V.ps v = s V.ps u - (2*r)*j := by
    apply twice; rw [et,hj]; sbRing
  refine ⟨v,?_,?_,?_,j,mass⟩
  · intro p; unfold v
    by_cases g : w p = 1
    · rw [ite_eq_left g]; exact hn p
    · rw [ite_eq_right g]; exact zle_refl _
  · intro y my
    obtain ⟨z,mz,hz⟩ := R.prod w m y my
    obtain ⟨a,ha⟩ := dv y my
    obtain ⟨b,hb⟩ := dv z mz
    have e : 2*F V v y = F V u y + F V u z := by
      unfold F; rw [← sm,← sa]; apply cong; intro p
      rw [← zmul_assoc,ev,hz]; sbRing
    refine ⟨a+b-j,twice ?_⟩
    rw [e,ha,hb,mass]; sbRing
  · rw [et]; exact zlt_of_add_one_le (by sbIneq zadd_one_le_of_lt h)

def MinLen (r b c : Int) : Prop :=
  ∀ {X : Type} {m : Nat} {A : Space X m} {E : Dual A}, Rich E →
  ∀ (u : X → Int), (∀ p, 0 ≤ u p) → Div E u r →
  ∀ t : Int, s A.ps u = b+r*t → c ≤ t

theorem minZero (r : Int) (p : 0 < r) : MinLen r 0 0 := by
  intro X m A E R u h _ t e
  have z := nn A.ps h
  rw [e,zzero_add] at z
  exact int_nonneg_of_pos_mul _ _ (fun le => znot_lt_of_le le p) z

theorem minStep (r b c r' b' c' digit L : Int) (sub : MinLen r' b' c')
    (a : r = 2*r') (bpos : 0 < b) (small : b < r) (w : b = b' + r'*digit)
    (l : digit + 2*(L-1) < c') (cc : c = 2*L+1) : MinLen r b c := by
  intro X m A E R u h dv t mass
  have rp := zlt_of_lt_of_le bpos (zle_of_lt small)
  have pos : 0 < s A.ps u := by
    have non := nn A.ps h
    cases zle_or_lt 0 t with
    | inl z => rw [mass]; exact zlt_of_lt_of_le bpos (zle_add_nonneg (zmul_nonneg (zle_of_lt rp) z))
    | inr z =>
      rw [mass] at non
      have g : b+1 ≤ r := small
      have f : (1:Int) ≤ 0 := by
        sbIneq zadd_le_add non (zadd_le_add g (zmul_le_mul_left (zle_of_lt rp) (zadd_one_le_of_lt z)))
      exact False.elim (zlt_irrefl _ f)
  rw [a] at dv
  obtain ⟨v,hv,vd,lt',j,eq⟩ := descend R h dv pos
  have ev : s A.ps v = b+r*(t-j) := by rw [eq,mass,a]; sbRing
  have z := sub R v hv vd (digit+2*(t-j)) (by rw [ev,w,a]; sbRing)
  have y : L ≤ t-j := by
    cases zle_or_lt L (t-j) with
    | inl e => exact e
    | inr e =>
      have q : digit+2*(t-j) ≤ digit+2*(L-1) := by
        sbIneq zadd_le_add (zadd_one_le_of_lt e) (zadd_one_le_of_lt e)
      exact False.elim (znot_lt_of_le (zle_trans z q) l)
  rw [ev,mass] at lt'
  rw [cc]
  cases zle_or_lt t (2*L) with
  | inr e => exact e
  | inl e =>
    have g : b ≤ 0 := by
      sbIneq zadd_le_add (zle_of_lt lt') (zmul_le_mul_left (zle_of_lt rp)
        (zadd_le_add e (zadd_le_add y y)))
    exact False.elim (znot_lt_of_le g bpos)
#print axioms minStep
#print axioms richCube

theorem linkLength (C : Family V k) (R : Rich D) {a b : Int}
    (h : Cap C a) (sz : (C.length : Int) = b+1)
    (r z c t scale : Int) (p : 0 < r)
    (kfit : pts k + 1 = 2*r) (nfit : pts n + 1 = (2*r)*scale)
    (dr : deficit n k a b = z + r*t)
    (fr : forced k (deficit n k a b) 1 (k-1) = z + r*c)
    (mn : MinLen r z c) : possible [lengthCut n k a b] := by
  have e : s V.ps (delta C a) = z+r*t := by rw [ds,sz]; exact dr
  have dv : Div D (delta C a) r := fun w m => divF C D w m a (2*r) scale kfit nfit
  have g := mn R (delta C a) (fun x => zsub_nonneg (h x)) dv t e
  have le : forced k (deficit n k a b) 1 (k-1) ≤ pts n*a - pts k*(C.length : Int) := by
    rw [fr,← ds,e]
    exact zadd_le_add (zle_refl _) (zmul_le_mul_left (zle_of_lt p) g)
  refine Or.inl ⟨[C.length,0], ⟨znn_ofNat _,zle_refl _,True.intro⟩, ?_, ?_, True.intro⟩
  · rw [twoRow,zc_int]; sbIneq le
  · rw [twoRow,zc_int,sz]; apply zle_of_eq; sbRing
#print axioms linkLength
theorem capTake (C : Family V k) {a : Int} (h : Cap C a) (t : Nat) : Cap (C.take t) a := by
  intro p
  apply zle_trans _ (h p)
  clear h
  unfold deg
  induction C generalizing t with
  | nil => cases t <;> exact zle_refl _
  | cons x l ih =>
    cases t with
    | zero => exact nn (x::l) (f := fun U => U.u p) (fun U => bn (U.bit p))
    | succ t => exact zadd_le_add (zle_refl _) (ih t)

theorem len1_0 : MinLen 1 0 0 := minZero _ (by decide +kernel)
theorem len2_1 : MinLen 2 1 1 := by
  apply minStep 2 1 1 1 0 0 1 0 len1_0 <;> decide +kernel
theorem len4_1 : MinLen 4 1 3 := by
  apply minStep 4 1 3 2 1 1 0 1 len2_1 <;> decide +kernel
theorem len8_5 : MinLen 8 5 3 := by
  apply minStep 8 5 3 4 1 3 1 1 len4_1 <;> decide +kernel
theorem len16_13 : MinLen 16 13 3 := by
  apply minStep 16 13 3 8 5 3 1 1 len8_5 <;> decide +kernel
theorem len8_1 : MinLen 8 1 5 := by
  apply minStep 8 1 5 4 1 3 0 2 len4_1 <;> decide +kernel
theorem len16_9 : MinLen 16 9 5 := by
  apply minStep 16 9 5 8 1 5 1 2 len8_1 <;> decide +kernel
theorem len32_9 : MinLen 32 9 7 := by
  apply minStep 32 9 7 16 9 5 0 3 len16_9 <;> decide +kernel
theorem len16_5 : MinLen 16 5 5 := by
  apply minStep 16 5 5 8 5 3 0 2 len8_5 <;> decide +kernel
theorem len32_5 : MinLen 32 5 7 := by
  apply minStep 32 5 7 16 5 5 0 3 len16_5 <;> decide +kernel
theorem len16_1 : MinLen 16 1 7 := by
  apply minStep 16 1 7 8 1 5 0 3 len8_1 <;> decide +kernel
theorem len32_17 : MinLen 32 17 7 := by
  apply minStep 32 17 7 16 1 7 1 3 len16_1 <;> decide +kernel
theorem len64_17 : MinLen 64 17 9 := by
  apply minStep 64 17 9 32 17 7 0 4 len32_17 <;> decide +kernel
theorem len64_9 : MinLen 64 9 9 := by
  apply minStep 64 9 9 32 9 7 0 4 len32_9 <;> decide +kernel
theorem len4_3 : MinLen 4 3 1 := by
  apply minStep 4 3 1 2 1 1 1 0 len2_1 <;> decide +kernel
theorem len8_7 : MinLen 8 7 1 := by
  apply minStep 8 7 1 4 3 1 1 0 len4_3 <;> decide +kernel
theorem len16_15 : MinLen 16 15 1 := by
  apply minStep 16 15 1 8 7 1 1 0 len8_7 <;> decide +kernel
theorem len32_15 : MinLen 32 15 3 := by
  apply minStep 32 15 3 16 15 1 0 1 len16_15 <;> decide +kernel
theorem len64_15 : MinLen 64 15 5 := by
  apply minStep 64 15 5 32 15 3 0 2 len32_15 <;> decide +kernel
theorem len32_25 : MinLen 32 25 5 := by
  apply minStep 32 25 5 16 9 5 1 2 len16_9 <;> decide +kernel
theorem len64_57 : MinLen 64 57 5 := by
  apply minStep 64 57 5 32 25 5 1 2 len32_25 <;> decide +kernel
theorem len128_57 : MinLen 128 57 7 := by
  apply minStep 128 57 7 64 57 5 0 3 len64_57 <;> decide +kernel
theorem len32_21 : MinLen 32 21 5 := by
  apply minStep 32 21 5 16 5 5 1 2 len16_5 <;> decide +kernel
theorem len64_21 : MinLen 64 21 7 := by
  apply minStep 64 21 7 32 21 5 0 3 len32_21 <;> decide +kernel
theorem len64_49 : MinLen 64 49 7 := by
  apply minStep 64 49 7 32 17 7 1 3 len32_17 <;> decide +kernel
theorem len128_113 : MinLen 128 113 7 := by
  apply minStep 128 113 7 64 49 7 1 3 len64_49 <;> decide +kernel
theorem len256_113 : MinLen 256 113 9 := by
  apply minStep 256 113 9 128 113 7 0 4 len128_113 <;> decide +kernel

theorem c11d6k5_bound {A : Space P 11} {E : Dual A} (R : Rich E) (C : Family A 5)
    (_hc : Code C 6) (h : Cap C 4974) : C.length ≤ 328442 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 328443
  have sz : (l.length : Int) = 328442+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c11d6k5_excluded
  exact linkLength (b := 328442) l R (capTake C h _) sz 16 13 3 2 64
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len16_13

theorem c12d6k6_bound {A : Space P 12} (C : Family A 6) (_hc : Code C 6)
    (h : Cap C 328442) : (C.length : Int) ≤ 21348730 :=
  linkShort C h c12d6k6_excluded

theorem c13d4k5_bound {A : Space P 13} (C : Family A 5) (_hc : Code C 4)
    (h : Cap C 27222468) : (C.length : Int) ≤ 7192878560 :=
  linkShort C h c13d4k5_excluded

theorem c14d4k6_bound {A : Space P 14} {E : Dual A} (R : Rich E) (C : Family A 6)
    (_hc : Code C 4) (h : Cap C 7192878560) : C.length ≤ 1870490943624 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 1870490943625
  have sz : (l.length : Int) = 1870490943624+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c14d4k6_excluded
  exact linkLength (b := 1870490943624) l R (capTake C h _) sz 32 9 7 3 256
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len32_9

theorem c14d8k6_bound {A : Space P 14} {E : Dual A} (R : Rich E) (C : Family A 6)
    (_hc : Code C 8) (h : Cap C 72127) : C.length ≤ 18756451 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 18756452
  have sz : (l.length : Int) = 18756451+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c14d8k6_excluded
  exact linkLength (b := 18756451) l R (capTake C h _) sz 32 5 7 5 256
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len32_5

theorem c15d4k7_bound {A : Space P 15} {E : Dual A} (R : Rich E) (C : Family A 7)
    (_hc : Code C 4) (h : Cap C 1870490943624) : C.length ≤ 482601391730136 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 482601391730137
  have sz : (l.length : Int) = 482601391730136+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c15d4k7_excluded
  exact linkLength (b := 482601391730136) l R (capTake C h _) sz 64 17 9 3 256
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len64_17

theorem c15d8k7_bound {A : Space P 15} {E : Dual A} (R : Rich E) (C : Family A 7)
    (_hc : Code C 8) (h : Cap C 18756451) : C.length ≤ 4839312043 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 4839312044
  have sz : (l.length : Int) = 4839312043+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c15d8k7_excluded
  exact linkLength (b := 4839312043) l R (capTake C h _) sz 64 9 9 5 256
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len64_9

theorem c16d4k8_bound {A : Space P 16} (C : Family A 8) (_hc : Code C 4)
    (h : Cap C 482601391730136) : (C.length : Int) ≤ 124028557674644952 :=
  linkShort C h c16d4k8_excluded

theorem c16d8k8_bound {A : Space P 16} (C : Family A 8) (_hc : Code C 8)
    (h : Cap C 4839312043) : (C.length : Int) ≤ 1243703195051 :=
  linkShort C h c16d8k8_excluded

theorem c17d10k7_bound {A : Space P 17} {E : Dual A} (R : Rich E) (C : Family A 7)
    (_hc : Code C 10) (h : Cap C 1099523) : C.length ≤ 1134768337 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 1134768338
  have sz : (l.length : Int) = 1134768337+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c17d10k7_excluded
  exact linkLength (b := 1134768337) l R (capTake C h _) sz 64 15 5 3 1024
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len64_15

theorem c18d4k4_bound {A : Space P 18} (C : Family A 4) (_hc : Code C 4)
    (h : Cap C 409035140) : (C.length : Int) ≤ 7148379913668 :=
  linkShort C h c18d4k4_excluded

theorem c18d8k6_bound {A : Space P 18} (C : Family A 6) (_hc : Code C 8)
    (h : Cap C 18472549) : (C.length : Int) ≤ 76864276389 :=
  linkShort C h c18d8k6_excluded

theorem c18d10k8_bound {A : Space P 18} {E : Dual A} (R : Rich E) (C : Family A 8)
    (_hc : Code C 10) (h : Cap C 1134768337) : C.length ≤ 1166555200649 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 1166555200650
  have sz : (l.length : Int) = 1166555200649+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c18d10k8_excluded
  exact linkLength (b := 1166555200649) l R (capTake C h _) sz 128 57 7 3 1024
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len128_57

theorem c19d4k5_bound {A : Space P 19} {E : Dual A} (R : Rich E) (C : Family A 5)
    (_hc : Code C 4) (h : Cap C 7148379913668) : C.length ≤ 120896859993459828 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 120896859993459829
  have sz : (l.length : Int) = 120896859993459828+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c19d4k5_excluded
  exact linkLength (b := 120896859993459828) l R (capTake C h _) sz 16 1 7 1 16384
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len16_1

theorem c19d8k7_bound {A : Space P 19} {E : Dual A} (R : Rich E) (C : Family A 7)
    (_hc : Code C 8) (h : Cap C 76864276389) : C.length ≤ 317314495079993 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 317314495079994
  have sz : (l.length : Int) = 317314495079993+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c19d8k7_excluded
  exact linkLength (b := 317314495079993) l R (capTake C h _) sz 64 21 7 6 4096
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len64_21

theorem c19d10k9_bound {A : Space P 19} {E : Dual A} (R : Rich E) (C : Family A 9)
    (_hc : Code C 10) (h : Cap C 1166555200649) : C.length ≤ 1196887918752761 := by
  apply Nat.le_of_not_lt
  intro lt'
  let l := C.take 1196887918752762
  have sz : (l.length : Int) = 1196887918752761+1 := by
    unfold l; rw [length_take_le _ _ lt']; rfl
  apply c19d10k9_excluded
  exact linkLength (b := 1196887918752761) l R (capTake C h _) sz 256 113 9 3 1024
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) len256_113
#print axioms c19d10k9_bound

def localT (V : Space P n) (u : P → Int) (p : P) :=
  s V.ps (fun q => u q * (u (V.third p q) - V.eq p q * u p))

theorem localMoment (D : Dual V) (u : P → Int) (p : P) :
    s D.fs (fun w => w p * (F V u w * F V u w)) =
    (D.fs.length : Int)*localT V u p := by
  have e : ∀ w : P → Int, w p * (F V u w * F V u w) =
      s V.ps (fun x => u x * w x) * (w p * F V u w) := by
    intro w; unfold F; sbRing
  unfold localT
  rw [cong D.fs e,weighted V.ps D.fs u (fun w => w p * F V u w) (fun x w => w x),← sm]
  apply cong; intro q
  rw [twisted]; sbRing

def poly (a b x : Int) := x*x + a*x + b
theorem evalSum (D : Dual V) (u : P → Int) (a b : Int) :
    s D.fs (fun w => poly a b (F V u w)) = (D.fs.length : Int)*(Q V u + b) := by
  unfold poly
  rw [sa,sa,sm,sc,square,meanF]; sbRing

theorem evalCond (D : Dual V) (u : P → Int) (p : P) (a b : Int) :
    s D.fs (fun w => w p * poly a b (F V u w)) =
    (D.fs.length : Int)*(localT V u p + a*u p) := by
  have e (w : P → Int) : w p * poly a b (F V u w) = w p * (F V u w * F V u w) +
      a*(F V u w * w p) + b*w p := by unfold poly; sbRing
  rw [cong _ e,sa,sa,sm,sm,localMoment,inversion,D.bal]; sbRing

theorem adjacent (x r : Int) : 0 ≤ (r*x)*(r*(x+1)) := by
  cases zle_or_lt 0 x with
  | inl z =>
    sbIneq zmul_nonneg (zsq_nonneg r) (zmul_nonneg z (znn_add z zzero_le_one))
  | inr z =>
    sbIneq zmul_nonneg (zsq_nonneg r)
      (zmul_nonneg (zneg_nonneg (zle_of_lt z)) (zneg_nonneg (zadd_one_le_of_lt z)))

theorem variance (D : Dual V) (u : P → Int) (p : P) (t r i : Int)
    (dv : ∀ w, w ∈ D.fs → ∃ j : Int, F V u w = s V.ps u - r*j)
    (e : s V.ps u + u p = r*i+t) :
    t*(r-t) ≤ Q V u - u p * u p - localT V u p := by
  let a := 2*(u p-t)+r
  let b := (u p-t)*(u p-t+r)
  have z (w : P → Int) (m : w ∈ D.fs) :
      0 ≤ poly a b (F V u w) - w p * poly a b (F V u w) := by
    obtain ⟨j,h⟩ := dv w m
    have eq : F V u w + u p - t = r*(i-j) := by rw [h]; sbEq e
    have aux : 0 ≤ poly a b (F V u w) := by
      have g := adjacent (i-j) r
      rw [zmul_add,← eq] at g
      unfold a b poly; sbIneq g
    cases D.sign w m p with
    | inl hw => rw [hw]; apply zle_of_eq; sbRing
    | inr hw => rw [hw]; sbIneq zadd_le_add aux aux
  have g := nm D.fs z
  rw [ss,evalSum,evalCond] at g
  unfold a b at g
  apply zle_of_mul_le_mul_left D.pos
  sbIneq g
#print axioms variance

def supp (x : Int) : Int := if x = 0 then 0 else 1

theorem suppNN (x : Int) : 0 ≤ supp x := by
  unfold supp; by_cases h : x = 0
  · rw [ite_eq_left h]; exact zle_refl _
  · rw [ite_eq_right h]; exact zzero_le_one

theorem secant (x m : Int) (b : 0 ≤ x) (h : x ≤ m) :
    x*x + m*supp x ≤ (m+1)*x := by
  unfold supp
  by_cases e : x=0
  · rw [ite_eq_left e,e]; apply zle_of_eq; sbRing
  · rw [ite_eq_right e]
    have g : 1 ≤ x := zlt_of_not_le (fun le => e (zle_antisymm le b))
    sbIneq zmul_nonneg (zsub_nonneg h) (zsub_nonneg g)

theorem supportMass (x m h : Int) (b : x ≤ m) (bit : Bit h)
    (z : h=1 → 1 ≤ x) :
    x + (m-1)*h ≤ m*supp x + h*(x-1) := by
  unfold supp
  by_cases e : x=0
  · rw [ite_eq_left e,e]
    cases bit with
    | inl a => rw [a]; apply zle_of_eq; sbRing
    | inr a => have w := z a; rw [e] at w; exact False.elim (zlt_irrefl _ w)
  · rw [ite_eq_right e]
    cases bit with
    | inl a => rw [a]; sbIneq b
    | inr a => rw [a]; apply zle_of_eq; sbRing

def extra (C : Family V k) (a : Int) (p : P) :=
  s V.ps (fun q => hole C p q * (delta C a q - 1))

theorem localBound (C : Family V k) (hc : Code C d) (dim : interCap k d = 1)
    {a : Int} (fit : pts n - 1 = (pts k - 1)*a) (pos : 0 < pts k - 1) (p : P) :
    (pts k-1)*delta C a p + 2*extra C a p ≤ localT V (delta C a) p := by
  let u := delta C a
  let g := fun q => hole C p q * (u q - 1)
  have e (q : P) : hole C p q + g q + g (V.third p q) ≤
      u q * (u (V.third p q) - V.eq p q * u p) := by
    unfold g
    rw [hthird]
    cases V.dec p q with
    | inl eq =>
      rw [← eq,V.diag,V.fix,hdiag]; apply zle_of_eq; sbRing
    | inr ne =>
      rw [V.off p q ne]
      cases hbit C hc dim p q with
      | inl z =>
        rw [z]
        have b := dnn C hc dim fit pos
        sbIneq zmul_nonneg (b q) (b (V.third p q))
      | inr z =>
        rw [z]
        have x := dne C hc dim fit pos (p := q) (q := p) (by rw [hsym]; exact z)
        have y := dne C hc dim fit pos (p := V.third p q) (q := p) (by rw [hsym,hthird]; exact z)
        sbIneq zmul_nonneg (zsub_nonneg x) (zsub_nonneg y)
  have m := mono V.ps e
  rw [sa,sa,V.perm p g,hsum C fit] at m
  unfold localT extra
  unfold g u at m
  sbIneq m
#print axioms localBound

theorem fourRow (a b c d x y z v : Int) :
    dotR [a,b,c,d] [x,y,z,v] = a*x+(b*y+(c*z+d*v)) := by
  change zc a * x + (zc b * y + (zc c*z + (zc d*v + 0))) = _
  rw [zc_int,zc_int,zc_int,zc_int,Int.add_zero]

theorem momentRows (C : Family V k) (D : Dual V) (hc : Code C d)
    (dim : interCap k d = 1) {a : Int} (fit : pts n - 1 = (pts k - 1)*a)
    (pos : 0 < pts k - 1) (scale : Int) (nf : pts n + 1 = (2^k)*scale)
    (kf : pts k-1 = 2*pts (k-1)) (p : P)
    (mx : ∀ q, delta C a q ≤ delta C a p) (z m i : Int)
    (mass : s V.ps (delta C a) = z) (mp : delta C a p = m)
    (et : z+m = (2^k)*i + ((z+m) % (2^k)))
    (tn : 0 ≤ ((z+m) % (2^k))*((2^k)-((z+m) % (2^k)))) :
    possible [moment k z m] := by
  let u := delta C a
  let t := (z+m) % (2^k)
  let v := t*((2^k)-t)
  let w := s V.ps (fun q => supp (u q))
  let b := 2*pts (k-1)*m
  have h := dnn C hc dim fit pos
  have hh (q : P) : hole C p q = 1 → 1 ≤ u q := by
    intro e; rw [hsym] at e; exact dne C hc dim fit pos e
  have ex : 0 ≤ extra C a p := by
    apply nn; intro q
    cases hbit C hc dim p q with
    | inl e => rw [e]; apply zle_of_eq; sbRing
    | inr e => rw [e,zone_mul]; exact zsub_nonneg (hh q e)
  have g1 := mono V.ps (fun q => secant _ _ (h q) (mx q))
  rw [sa,sm,sm,mass,mp] at g1
  have g2 := mono V.ps (fun q => supportMass _ _ _ (mx q) (hbit C hc dim p q) (hh q))
  rw [sa,sa,sm,sm,mass,hsum C fit,mp,kf] at g2
  have g3 := localBound C hc dim fit pos p
  rw [mp,kf] at g3
  have g4 := variance D u p t (2^k) i
    (fun y my => divF C D y my a (2^k) scale (by unfold pts; sbRing) nf)
    (by unfold u; rw [mass,mp]; exact et)
  unfold u at g4
  rw [mp] at g4
  refine Or.inl ⟨[Q V u,w,extra C a p,v],
    ⟨nn _ (fun q => zsq_nonneg (u q)), nn _ (fun q => suppNN (u q)), ex, tn, True.intro⟩,
    ?_, ?_, ?_, ?_, True.intro⟩
  · rw [fourRow,zc_int]
    change 1*Q V u+(m*w+(0*extra C a p+0*v)) ≤ (m+1)*z
    unfold Q w u; sbIneq g1
  · rw [fourRow,zc_int]
    change 0*Q V u+((-m)*w+((-1)*extra C a p+0*v)) ≤ -z-(m-1)*b
    unfold extra w u b; sbIneq g2
  · rw [fourRow,zc_int]
    change (-1)*Q V u+(0*w+(2*extra C a p+1*v)) ≤ -m*m-b
    unfold u v b; sbIneq zadd_le_add g3 g4
  · rw [fourRow,zc_int]
    change 0*Q V u+(0*w+(0*extra C a p+(-1)*v)) ≤ -t*((2^k)-t)
    unfold v; apply zle_of_eq; sbRing
#print axioms momentRows

theorem maximum (l : List P) (u : P → Int) (pos : 0 < s l u) :
    ∃ p, p ∈ l ∧ 0 < u p ∧ ∀ y, y ∈ l → u y ≤ u p := by
  have aux (r : List P) :
      (∀ x, x ∈ r → u x ≤ 0) ∨ (∃ p, p ∈ r ∧ 0 < u p ∧ ∀ y, y ∈ r → u y ≤ u p) := by
    induction r with
    | nil => left; intro x h; cases h
    | cons x r ih =>
      have top (h : 0 < u x) (b : ∀ y, y ∈ r → u y ≤ u x) :
          ∃ p, p ∈ x::r ∧ 0 < u p ∧ ∀ y, y ∈ x::r → u y ≤ u p := by
        refine ⟨x,.head _,h,?_⟩
        intro y m
        cases m with
        | head => exact zle_refl _
        | tail _ g => exact b y g
      cases ih with
      | inl h =>
        cases zle_or_lt (u x) 0 with
        | inl z =>
          left; intro y m
          cases m with
          | head => exact z
          | tail _ g => exact h y g
        | inr z => right; exact top z (fun y g => zle_trans (h y g) (zle_of_lt z))
      | inr h =>
        obtain ⟨p,m,g,b⟩ := h
        right
        cases zle_or_lt (u x) (u p) with
        | inl z =>
          refine ⟨p,.tail _ m,g,?_⟩
          intro y my
          cases my with
          | head => exact z
          | tail _ gy => exact b y gy
        | inr z => exact top (zlt_of_lt_of_le g (zle_of_lt z)) (fun y gy => zle_trans (b y gy) (zle_of_lt z))
  cases aux l with
  | inr e => exact e
  | inl e =>
    have g := nm l (f := fun x => 0-u x) (fun x m => zsub_nonneg (e x m))
    rw [ss,sc,Int.mul_zero] at g
    exact False.elim (znot_lt_of_le (by sbIneq g) pos)

def Realizable (k : Nat) (z x : Int) :=
  ∀ i : Int, z+x = (2^k)*i + ((z+x)%(2^k)) →
    0 ≤ ((z+x)%(2^k))*((2^k)-((z+x)%(2^k))) → possible [moment k z x]

theorem cover (k : Nat) (z m i : Int) (l : List Cert)
    (e : z+m = (2^k)*i + ((z+m)%(2^k)))
    (nn' : 0 ≤ ((z+m)%(2^k))*((2^k)-((z+m)%(2^k))))
    (rest : ∀ p, m+1 ≤ p → pts k * p ≤ z → Realizable k z p → possible l)
    (p : Int) (h : m ≤ p) (b : pts k * p ≤ z) (r : Realizable k z p) :
    possible (moment k z m :: l) := by
  cases zle_or_lt p m with
  | inl le =>
    have t := zle_antisymm le h
    subst p
    cases r i e nn' with
    | inl y => exact Or.inl y
    | inr no => exact False.elim no
  | inr lt' => exact Or.inr (rest _ lt' b r)

theorem finishCases (k : Nat) (z m : Int) (pos : 0 ≤ pts k) (over : z < pts k*m)
    (p : Int) (h : m ≤ p) (b : pts k * p ≤ z) (_ : Realizable k z p) : possible [] :=
  False.elim (znot_lt_of_le (zle_trans (zmul_le_mul_left pos h) b) over)

theorem linkMoment (C : Family V k) (D : Dual V) (hc : Code C d)
    (dim : interCap k d = 1) (a : Int) (fit : pts n - 1 = (pts k - 1)*a)
    (pos : 0 < pts k - 1) (scale : Int) (nf : pts n + 1 = (2^k)*scale)
    (kf : pts k-1 = 2*pts (k-1)) (z : Int)
    (mass : pts n*a - pts k*(C.length : Int) = z) (zp : 0 < z)
    (l : List Cert) (cases' : ∀ p, 1 ≤ p → pts k*p ≤ z → Realizable k z p → possible l) :
    possible l := by
  have e := (ds C a).trans mass
  obtain ⟨p,_,hp,hm⟩ := maximum V.ps (delta C a) (by rw [e]; exact zp)
  have g := dmax C hc dim fit pos p
  rw [e] at g
  apply cases' _ hp g
  intro i eq tn
  exact momentRows C D hc dim fit pos scale nf kf p (fun q => hm q (V.all q)) z _ i e rfl eq tn
#print axioms linkMoment

theorem c11d4k3_bound {A : Space P 11} (E : Dual A) (C : Family A 3) (hc : Code C 4) :
    C.length ≤ 99716 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c11d4k3_excluded
  exact linkMoment (C.take 99717) E (List.Pairwise.take hc) rfl 341
    (by decide +kernel) (by decide +kernel) 256 rfl rfl 8
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c11d4k3
    (cover 3 8 1 1 _ (by decide +kernel) (by decide +kernel) (
      finishCases 3 8 2 (by decide +kernel) (by decide +kernel)))
#print axioms c11d4k3_bound

theorem c13d8k5_bound {A : Space P 13} (E : Dual A) (C : Family A 5) (hc : Code C 8) :
    C.length ≤ 72127 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c13d8k5_excluded
  exact linkMoment (C.take 72128) E (List.Pairwise.take hc) rfl 273
    (by decide +kernel) (by decide +kernel) 256 rfl rfl 175
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c13d8k5
    (cover 5 175 1 5 _ (by decide +kernel) (by decide +kernel) (
      cover 5 175 2 5 _ (by decide +kernel) (by decide +kernel) (
      cover 5 175 3 5 _ (by decide +kernel) (by decide +kernel) (
      cover 5 175 4 5 _ (by decide +kernel) (by decide +kernel) (
      cover 5 175 5 5 _ (by decide +kernel) (by decide +kernel) (
      finishCases 5 175 6 (by decide +kernel) (by decide +kernel)))))))
#print axioms c13d8k5_bound

theorem c16d10k6_bound {A : Space P 16} (E : Dual A) (C : Family A 6) (hc : Code C 10) :
    C.length ≤ 1099523 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c16d10k6_excluded
  exact linkMoment (C.take 1099524) E (List.Pairwise.take hc) rfl 1057
    (by decide +kernel) (by decide +kernel) 1024 rfl rfl 483
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c16d10k6
    (cover 6 483 1 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 2 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 3 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 4 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 5 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 6 7 _ (by decide +kernel) (by decide +kernel) (
      cover 6 483 7 7 _ (by decide +kernel) (by decide +kernel) (
      finishCases 6 483 8 (by decide +kernel) (by decide +kernel)))))))))
#print axioms c16d10k6_bound

theorem c17d4k3_bound {A : Space P 17} (E : Dual A) (C : Family A 3) (hc : Code C 4) :
    C.length ≤ 409035140 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c17d4k3_excluded
  exact linkMoment (C.take 409035141) E (List.Pairwise.take hc) rfl 21845
    (by decide +kernel) (by decide +kernel) 16384 rfl rfl 8
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c17d4k3
    (cover 3 8 1 1 _ (by decide +kernel) (by decide +kernel) (
      finishCases 3 8 2 (by decide +kernel) (by decide +kernel)))
#print axioms c17d4k3_bound

theorem c17d8k5_bound {A : Space P 17} (E : Dual A) (C : Family A 5) (hc : Code C 8) :
    C.length ≤ 18472549 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c17d8k5_excluded
  exact linkMoment (C.take 18472550) E (List.Pairwise.take hc) rfl 4369
    (by decide +kernel) (by decide +kernel) 4096 rfl rfl 149
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c17d8k5
    (cover 5 149 1 4 _ (by decide +kernel) (by decide +kernel) (
      cover 5 149 2 4 _ (by decide +kernel) (by decide +kernel) (
      cover 5 149 3 4 _ (by decide +kernel) (by decide +kernel) (
      cover 5 149 4 4 _ (by decide +kernel) (by decide +kernel) (
      finishCases 5 149 5 (by decide +kernel) (by decide +kernel))))))
#print axioms c17d8k5_bound

theorem c19d12k7_bound {A : Space P 19} (E : Dual A) (C : Family A 7) (hc : Code C 12) :
    C.length ≤ 17177612 := by
  apply Nat.le_of_not_lt
  intro lt'
  apply c19d12k7_excluded
  exact linkMoment (C.take 17177613) E (List.Pairwise.take hc) rfl 4161
    (by decide +kernel) (by decide +kernel) 4096 rfl rfl 1356
    (by rw [length_take_le _ _ lt']; decide +kernel) (by decide +kernel) c19d12k7
    (cover 7 1356 1 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 2 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 3 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 4 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 5 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 6 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 7 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 8 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 9 10 _ (by decide +kernel) (by decide +kernel) (
      cover 7 1356 10 10 _ (by decide +kernel) (by decide +kernel) (
      finishCases 7 1356 11 (by decide +kernel) (by decide +kernel))))))))))))
#print axioms c19d12k7_bound

structure SectionAt (D : Dual V) (p : P) where
  w : P → Int
  mem : w ∈ D.fs
  out : w p = -1

theorem chooseSection (D : Dual V) (p : P) : Nonempty (SectionAt D p) := by
  have aux (l : List (P → Int)) :
      (∀ w, w ∈ l → w p ≠ -1) ∨ (∃ w, w ∈ l ∧ w p = -1) := by
    induction l with
    | nil => left; intro w m; cases m
    | cons w l ih =>
      by_cases h : w p = -1
      · exact Or.inr ⟨w,.head _,h⟩
      cases ih with
      | inr e => obtain ⟨y,m,z⟩ := e; exact Or.inr ⟨y,.tail _ m,z⟩
      | inl e =>
        left; intro y m
        cases m with
        | head => exact h
        | tail _ g => exact e y g
  cases aux D.fs with
  | inr e => obtain ⟨w,m,z⟩ := e; exact ⟨⟨w,m,z⟩⟩
  | inl e =>
    have g (w) (m : w ∈ D.fs) : w p = 1 := (D.sign w m p).resolve_right (e w m)
    have t := D.bal p
    rw [cm _ g,sc] at t
    exact False.elim (znot_lt_of_le (by sbIneq zle_of_eq t) D.pos)

namespace SectionAt
variable {p : P} (H : SectionAt D p)
abbrev Pt := {x : P // H.w x = 1}
def points : List P → List H.Pt
  | [] => []
  | x::l => if h : H.w x = 1 then ⟨x,h⟩::points l else points l

def extend (f : H.Pt → Int) (q : P) := if h : H.w q = 1 then f ⟨q,h⟩ else 0

theorem restricted (l : List P) (f : H.Pt → Int) :
    s (H.points l) f = s l (H.extend f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change _ = H.extend f x + s l (H.extend f)
    rw [points,← ih]
    unfold extend
    by_cases h : H.w x = 1
    · rw [dite_eq_left h,dite_eq_left h]; rfl
    · rw [dite_eq_right h,dite_eq_right h,zzero_add]

theorem contains (x : H.Pt) : x ∈ H.points V.ps := by
  have aux (l : List P) (m : x.val ∈ l) : x ∈ H.points l := by
    induction m with
    | head => rw [points,dite_eq_left x.property]; exact .head _
    | tail y _ ih =>
      rw [points]
      by_cases h : H.w y = 1
      · rw [dite_eq_left h]; exact .tail _ ih
      · rw [dite_eq_right h]; exact ih
  exact aux _ (V.all _)

theorem split (f : P → Int) (invar : ∀ y, f (V.third p y) = f y) :
    s V.ps f = f p + 2*s (H.points V.ps) (fun x => f x.val) := by
  let g := H.extend (fun x => f x.val)
  have ep (q : P) : f q = V.eq p q * f q + g q + g (V.third p q) := by
    unfold g extend
    cases V.dec p q with
    | inl e =>
      rw [← e,V.fix,V.diag,dite_eq_right (by rw [H.out]; decide +kernel)]
      sbRing
    | inr e =>
      rw [V.off p q e]
      have tw := D.mul H.w H.mem p q e
      rw [H.out] at tw
      cases D.sign H.w H.mem q with
      | inl y =>
        rw [dite_eq_left y,dite_eq_right (by rw [← tw,y]; decide +kernel)]
        change f q = 0*f q + f q + 0; sbRing
      | inr y =>
        have t : H.w (V.third p q) = 1 := by rw [← tw,y]; rfl
        rw [dite_eq_left t,dite_eq_right (by rw [y]; decide +kernel)]
        change f q = 0*f q + 0 + f (V.third p q)
        rw [invar]; sbRing
  have e := cong V.ps ep
  rw [sa,sa,V.pick,V.perm p g] at e
  rw [H.restricted]
  unfold g at e; sbEq e

theorem closed (x : H.Pt) (y : P) : H.w (V.third x.val y) = H.w y := by
  cases V.dec x.val y with
  | inl e => rw [← e,V.fix]
  | inr e => rw [← D.mul H.w H.mem _ _ e,x.property,zone_mul]

def third (x y : H.Pt) : H.Pt := ⟨V.third x.val y.val,(H.closed x y.val).trans y.property⟩

def plane (m : Nat) (size : pts n = 1+2*pts m) : Space H.Pt m where
  ps := H.points V.ps
  all := H.contains
  size := by
    have e := H.split (fun _ => 1) (fun _ => rfl)
    rw [sc,sc,V.size,size] at e
    apply twice; sbEq e.symm
  eq := fun x y => V.eq x.val y.val
  diag := fun x => V.diag x.val
  off := fun x y ne => V.off _ _ (fun e => ne (Subtype.ext e))
  dec := by
    intro x y
    cases V.dec x.val y.val with
    | inl e => exact Or.inl (Subtype.ext e)
    | inr e => exact Or.inr (fun eq => e (congrArg Subtype.val eq))
  pick := by
    intro x f
    have e := V.pick x.val (H.extend f)
    have t : H.extend f x.val = f x := by unfold extend; rw [dite_eq_left x.property]
    rw [t] at e
    rw [H.restricted]
    refine Eq.trans (cong _ ?_) e
    intro y
    unfold extend
    by_cases h : H.w y = 1
    · rw [dite_eq_left h,dite_eq_left h]
    · rw [dite_eq_right h,dite_eq_right h,Int.mul_zero]
  third := H.third
  fix := fun x => Subtype.ext (V.fix _)
  different := fun x y ne eq => V.different _ _ (fun e => ne (Subtype.ext e)) (congrArg Subtype.val eq)
  perm := by
    intro x f
    rw [H.restricted,H.restricted,← V.perm x.val (H.extend f)]
    apply cong; intro y
    unfold extend
    by_cases h : H.w y = 1
    · rw [dite_eq_left h,dite_eq_left ((H.closed x y).trans h)]; rfl
    · rw [dite_eq_right h,dite_eq_right (by rw [H.closed]; exact h)]

def res (v : P → Int) (x : H.Pt) := v x.val

def chars (m : Nat) (size : pts n = 1+2*pts m) : Dual (H.plane m size) where
  fs := D.fs.map H.res
  pos := by
    have e := mapSum D.fs H.res (fun _ => 1)
    rw [sc,sc] at e
    have g : ((D.fs.map H.res).length : Int) = (D.fs.length : Int) := by sbEq e
    rw [g]; exact D.pos
  sign := by
    intro v mv x
    obtain ⟨w,mw,rfl⟩ := preimageMem H.res mv
    exact D.sign w mw _
  mul := by
    intro v mv x y ne
    obtain ⟨w,mw,rfl⟩ := preimageMem H.res mv
    exact D.mul w mw x.val y.val (fun e => ne (Subtype.ext e))
  bal := by intro x; rw [mapSum]; exact D.bal _

theorem rich (m : Nat) (size : pts n = 1+2*pts m) (R : Rich D) :
    Rich (H.chars m size) := by
  constructor
  · obtain ⟨w,mw,hw⟩ := R.one
    exact ⟨H.res w,imageMem H.res mw,fun x => hw x.val⟩
  · intro u mu v mv
    obtain ⟨w,mw,rfl⟩ := preimageMem H.res mu
    obtain ⟨y,my,rfl⟩ := preimageMem H.res mv
    obtain ⟨z,mz,hz⟩ := R.prod w mw y my
    exact ⟨H.res z,imageMem H.res mz,fun x => hz x.val⟩

variable {m j : Nat} (sz : pts n = 1+2*pts m) (kk : pts k = 1+2*pts j)
include kk in
def quotient (U : Flat V k) (hu : U.u p = 1) : Flat (H.plane m sz) j where
  u := H.res U.u
  bit := fun x => U.bit x.val
  card := by
    have e := H.split U.u (fun q => U.closed p q hu)
    rw [U.card,kk,hu] at e
    change s (H.points V.ps) (fun x => U.u x.val) = pts j
    apply twice; sbEq e.symm
  closed := fun x y h => U.closed x.val y.val h

include kk in
def slice : Family V k → Family (H.plane m sz) j
  | [] => []
  | U::l => if h : U.u p = 1 then H.quotient sz kk U h :: slice l else slice l

theorem count (C : Family V k) : ((H.slice sz kk C).length : Int) = deg C p := by
  induction C with
  | nil => rfl
  | cons U l ih =>
    change _ = U.u p + deg l p
    rw [slice]
    cases U.bit p with
    | inl z => rw [dite_eq_right (by rw [z]; decide +kernel),z,zzero_add,ih]
    | inr z =>
      rw [dite_eq_left z,z]
      change ((H.slice sz kk l).length : Int)+1 = _
      rw [ih,zadd_comm]

theorem origin (C : Family V k) (Y : Flat (H.plane m sz) j) (my : Y ∈ H.slice sz kk C) :
    ∃ U, U ∈ C ∧ ∃ h, Y = H.quotient sz kk U h := by
  induction C with
  | nil => cases my
  | cons U l ih =>
    have next (h : Y ∈ H.slice sz kk l) : ∃ W, W ∈ U::l ∧ ∃ e, Y = H.quotient sz kk W e := by
      obtain ⟨W,mw,t⟩ := ih h
      exact ⟨W,.tail _ mw,t⟩
    rw [slice] at my
    by_cases h : U.u p = 1
    · rw [dite_eq_left h] at my
      cases my with
      | head => exact ⟨U,.head _,h,rfl⟩
      | tail _ g => exact next g
    · rw [dite_eq_right h] at my; exact next my

theorem dist (df : interCap k d = 1+2*interCap j d)
    (C : Family V k) (hc : Code C d) : Code (H.slice sz kk C) d := by
  induction C with
  | nil => exact List.Pairwise.nil
  | cons U l ih =>
    cases hc with
    | cons hd tl =>
      rw [slice]
      by_cases h : U.u p = 1
      · rw [dite_eq_left h]
        refine List.Pairwise.cons ?_ (ih tl)
        intro Y my
        obtain ⟨W,mw,e,rfl⟩ := H.origin sz kk l Y my
        have b := hd W mw
        have z := H.split (fun q => U.u q * W.u q)
          (by intro q; rw [U.closed p q h,W.closed p q e])
        rw [z,df,h,e] at b
        change s (H.points V.ps) (fun x => U.u x.val * W.u x.val) ≤ interCap j d
        apply zle_of_mul_le_mul_left (show (0:Int) < 2 by decide +kernel)
        sbIneq b
      · rw [dite_eq_right h]; exact ih tl
end SectionAt

def Upper (n d k : Nat) (a : Int) := ∀ {X : Type} {A : Space X n} {E : Dual A},
  Rich E → ∀ C : Family A k, Code C d → (C.length : Int) ≤ a

theorem previous {m j : Nat} {a : Int} (old : Upper m d j a)
    (sz : pts n = 1+2*pts m) (kk : pts k = 1+2*pts j)
    (df : interCap k d = 1+2*interCap j d)
    (R : Rich D) (C : Family V k) (hc : Code C d) : Cap C a := by
  intro p
  obtain ⟨H⟩ := chooseSection D p
  rw [← H.count sz kk C]
  exact old (H.rich m sz R) _ (H.dist sz kk df C hc)
#print axioms previous

def BinaryBound (n d k : Nat) (b : Int) (sz : (cube n).order = pts n + 1) :=
  ∀ C : Family ((cube n).project n sz) k, Code C d → (C.length : Int) ≤ b

theorem concrete {b : Int} (ub : Upper n d k b) (sz : (cube n).order = pts n + 1) :
    BinaryBound n d k b sz := ub (richCube (cube n) sz)

theorem upper_c10d6k4 : Upper 10 6 4 4974 := by
  intro X A E R C h
  exact zcast_le (c10d6k4_bound E C h)

theorem binary_c10d6k4 : BinaryBound 10 6 4 4974 rfl := concrete upper_c10d6k4 rfl
#print axioms binary_c10d6k4

theorem upper_c11d4k3 : Upper 11 4 3 99716 := by
  intro X A E R C h
  exact zcast_le (c11d4k3_bound E C h)

theorem binary_c11d4k3 : BinaryBound 11 4 3 99716 rfl := concrete upper_c11d4k3 rfl
#print axioms binary_c11d4k3

theorem upper_c11d6k5 : Upper 11 6 5 328442 := by
  intro X A E R C h
  exact zcast_le (c11d6k5_bound R C h (previous upper_c10d6k4 rfl rfl rfl R C h))

theorem binary_c11d6k5 : BinaryBound 11 6 5 328442 rfl := concrete upper_c11d6k5 rfl
#print axioms binary_c11d6k5

theorem upper_c12d4k4 : Upper 12 4 4 27222468 := by
  intro X A E R C h
  exact c12d4k4_bound C h (previous upper_c11d4k3 rfl rfl rfl R C h)

theorem binary_c12d4k4 : BinaryBound 12 4 4 27222468 rfl := concrete upper_c12d4k4 rfl
#print axioms binary_c12d4k4

theorem upper_c12d6k6 : Upper 12 6 6 21348730 := by
  intro X A E R C h
  exact c12d6k6_bound C h (previous upper_c11d6k5 rfl rfl rfl R C h)

theorem binary_c12d6k6 : BinaryBound 12 6 6 21348730 rfl := concrete upper_c12d6k6 rfl
#print axioms binary_c12d6k6

theorem upper_c13d4k5 : Upper 13 4 5 7192878560 := by
  intro X A E R C h
  exact c13d4k5_bound C h (previous upper_c12d4k4 rfl rfl rfl R C h)

theorem binary_c13d4k5 : BinaryBound 13 4 5 7192878560 rfl := concrete upper_c13d4k5 rfl
#print axioms binary_c13d4k5

theorem upper_c13d8k5 : Upper 13 8 5 72127 := by
  intro X A E R C h
  exact zcast_le (c13d8k5_bound E C h)

theorem binary_c13d8k5 : BinaryBound 13 8 5 72127 rfl := concrete upper_c13d8k5 rfl
#print axioms binary_c13d8k5

theorem upper_c14d4k6 : Upper 14 4 6 1870490943624 := by
  intro X A E R C h
  exact zcast_le (c14d4k6_bound R C h (previous upper_c13d4k5 rfl rfl rfl R C h))

theorem binary_c14d4k6 : BinaryBound 14 4 6 1870490943624 rfl := concrete upper_c14d4k6 rfl
#print axioms binary_c14d4k6

theorem upper_c14d8k6 : Upper 14 8 6 18756451 := by
  intro X A E R C h
  exact zcast_le (c14d8k6_bound R C h (previous upper_c13d8k5 rfl rfl rfl R C h))

theorem binary_c14d8k6 : BinaryBound 14 8 6 18756451 rfl := concrete upper_c14d8k6 rfl
#print axioms binary_c14d8k6

theorem upper_c15d4k7 : Upper 15 4 7 482601391730136 := by
  intro X A E R C h
  exact zcast_le (c15d4k7_bound R C h (previous upper_c14d4k6 rfl rfl rfl R C h))

theorem binary_c15d4k7 : BinaryBound 15 4 7 482601391730136 rfl := concrete upper_c15d4k7 rfl
#print axioms binary_c15d4k7

theorem upper_c15d8k7 : Upper 15 8 7 4839312043 := by
  intro X A E R C h
  exact zcast_le (c15d8k7_bound R C h (previous upper_c14d8k6 rfl rfl rfl R C h))

theorem binary_c15d8k7 : BinaryBound 15 8 7 4839312043 rfl := concrete upper_c15d8k7 rfl
#print axioms binary_c15d8k7

theorem upper_c16d4k8 : Upper 16 4 8 124028557674644952 := by
  intro X A E R C h
  exact c16d4k8_bound C h (previous upper_c15d4k7 rfl rfl rfl R C h)

theorem binary_c16d4k8 : BinaryBound 16 4 8 124028557674644952 rfl := concrete upper_c16d4k8 rfl
#print axioms binary_c16d4k8

theorem upper_c16d8k8 : Upper 16 8 8 1243703195051 := by
  intro X A E R C h
  exact c16d8k8_bound C h (previous upper_c15d8k7 rfl rfl rfl R C h)

theorem binary_c16d8k8 : BinaryBound 16 8 8 1243703195051 rfl := concrete upper_c16d8k8 rfl
#print axioms binary_c16d8k8

theorem upper_c16d10k6 : Upper 16 10 6 1099523 := by
  intro X A E R C h
  exact zcast_le (c16d10k6_bound E C h)

theorem binary_c16d10k6 : BinaryBound 16 10 6 1099523 rfl := concrete upper_c16d10k6 rfl
#print axioms binary_c16d10k6

theorem upper_c17d4k3 : Upper 17 4 3 409035140 := by
  intro X A E R C h
  exact zcast_le (c17d4k3_bound E C h)

theorem binary_c17d4k3 : BinaryBound 17 4 3 409035140 rfl := concrete upper_c17d4k3 rfl
#print axioms binary_c17d4k3

theorem upper_c17d8k5 : Upper 17 8 5 18472549 := by
  intro X A E R C h
  exact zcast_le (c17d8k5_bound E C h)

theorem binary_c17d8k5 : BinaryBound 17 8 5 18472549 rfl := concrete upper_c17d8k5 rfl
#print axioms binary_c17d8k5

theorem upper_c17d10k7 : Upper 17 10 7 1134768337 := by
  intro X A E R C h
  exact zcast_le (c17d10k7_bound R C h (previous upper_c16d10k6 rfl rfl rfl R C h))

theorem binary_c17d10k7 : BinaryBound 17 10 7 1134768337 rfl := concrete upper_c17d10k7 rfl
#print axioms binary_c17d10k7

theorem upper_c18d4k4 : Upper 18 4 4 7148379913668 := by
  intro X A E R C h
  exact c18d4k4_bound C h (previous upper_c17d4k3 rfl rfl rfl R C h)

theorem binary_c18d4k4 : BinaryBound 18 4 4 7148379913668 rfl := concrete upper_c18d4k4 rfl
#print axioms binary_c18d4k4

theorem upper_c18d8k6 : Upper 18 8 6 76864276389 := by
  intro X A E R C h
  exact c18d8k6_bound C h (previous upper_c17d8k5 rfl rfl rfl R C h)

theorem binary_c18d8k6 : BinaryBound 18 8 6 76864276389 rfl := concrete upper_c18d8k6 rfl
#print axioms binary_c18d8k6

theorem upper_c18d10k8 : Upper 18 10 8 1166555200649 := by
  intro X A E R C h
  exact zcast_le (c18d10k8_bound R C h (previous upper_c17d10k7 rfl rfl rfl R C h))

theorem binary_c18d10k8 : BinaryBound 18 10 8 1166555200649 rfl := concrete upper_c18d10k8 rfl
#print axioms binary_c18d10k8

theorem upper_c19d4k5 : Upper 19 4 5 120896859993459828 := by
  intro X A E R C h
  exact zcast_le (c19d4k5_bound R C h (previous upper_c18d4k4 rfl rfl rfl R C h))

theorem binary_c19d4k5 : BinaryBound 19 4 5 120896859993459828 rfl := concrete upper_c19d4k5 rfl
#print axioms binary_c19d4k5

theorem upper_c19d8k7 : Upper 19 8 7 317314495079993 := by
  intro X A E R C h
  exact zcast_le (c19d8k7_bound R C h (previous upper_c18d8k6 rfl rfl rfl R C h))

theorem binary_c19d8k7 : BinaryBound 19 8 7 317314495079993 rfl := concrete upper_c19d8k7 rfl
#print axioms binary_c19d8k7

theorem upper_c19d10k9 : Upper 19 10 9 1196887918752761 := by
  intro X A E R C h
  exact zcast_le (c19d10k9_bound R C h (previous upper_c18d10k8 rfl rfl rfl R C h))

theorem binary_c19d10k9 : BinaryBound 19 10 9 1196887918752761 rfl := concrete upper_c19d10k9 rfl
#print axioms binary_c19d10k9

theorem upper_c19d12k7 : Upper 19 12 7 17177612 := by
  intro X A E R C h
  exact zcast_le (c19d12k7_bound E C h)

theorem binary_c19d12k7 : BinaryBound 19 12 7 17177612 rfl := concrete upper_c19d12k7 rfl
#print axioms binary_c19d12k7

end SubspaceBounds.Binary

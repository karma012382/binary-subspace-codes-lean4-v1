import SubspaceBounds.Linear

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace SubspaceBounds.Certificates
open SubspaceBounds.Arithmetic SubspaceBounds.Linear
abbrev Cert := Sys × List Int

def accepted : List Cert → Bool
  | [] => true
  | (s,y) :: cs => checkFarkasInfeasibleBool s y && accepted cs

def possible : List Cert → Prop
  | [] => False
  | (s,_) :: cs => (∃ x : List Int, NonNeg x ∧ Sat s x) ∨ possible cs

theorem sound : ∀ cs, accepted cs = true → ¬ possible cs
  | [], _, h => h
  | (s,y) :: cs, h, hp => by
    cases hp with
    | inl p => exact farkas_infeasible_sound (S := s) (y := y) (band_left h) p
    | inr p => exact sound cs (band_right h) p

def pts (n : Nat) : Int := 2^n - 1
def deficit (n k : Nat) (a b : Int) := pts n * a - pts k * (b+1)

def cubic (b : Int) : Cert :=
  let d := deficit 10 4 73 b
  let h := d / 2
  ( [([1,0],(d / 15)*d), ([7,-1],2*(7*d / 3)),
     ([24+32-3*h,3],4*h*(h-24)*(h-32))], [4,3,1] )

def shorten (n k : Nat) (a b : Int) : Cert :=
  ([([pts k],pts n*a), ([-1],-(b+1))],[1,pts k])

def forced (k : Nat) (z power : Int) : Nat → Int
  | 0 => 0
  | r+1 =>
    let term := ((z / power) % 2) * (2^k - power)
    term + forced k (z-term) (2*power) r

def lengthCut (n k : Nat) (a b : Int) : Cert :=
  let w := forced k (deficit n k a b) 1 (k-1)
  ([([pts k,2^(k-1)],pts n*a-w), ([-1,0],-(b+1))],[1,pts k])

def moment (k : Nat) (d m : Int) : Cert :=
  let u := 2*pts (k-1)*m
  let t := (d+m) % (2^k)
  ( [([1,m,0,0],(m+1)*d), ([0,-m,-1,0],-d-(m-1)*u),
     ([-1,0,2,1],-m*m-u), ([0,0,0,-1],-t*(2^k-t))], [1,1,1,1] )

def moments (n k : Nat) (a b : Int) : List Cert :=
  let d := deficit n k a b
  (List.range (d / pts k).toNat).map fun i => moment k d (i+1 : Nat)
#print axioms sound
def c10d6k4 : List Cert := [cubic 4974]
theorem c10d6k4_check : (accepted c10d6k4 && Nat.beq c10d6k4.length 1) = true := by decide +kernel
theorem c10d6k4_excluded : ¬ possible c10d6k4 := sound _ (band_left c10d6k4_check)
#print axioms c10d6k4_check
#print axioms c10d6k4_excluded

def c11d4k3 : List Cert := moments 11 3 341 99716
theorem c11d4k3_check : (accepted c11d4k3 && Nat.beq c11d4k3.length 1) = true := by decide +kernel
theorem c11d4k3_excluded : ¬ possible c11d4k3 := sound _ (band_left c11d4k3_check)
#print axioms c11d4k3_check
#print axioms c11d4k3_excluded

def c11d6k5 : List Cert := [lengthCut 11 5 4974 328442]
theorem c11d6k5_check : (accepted c11d6k5 && Nat.beq c11d6k5.length 1) = true := by decide +kernel
theorem c11d6k5_excluded : ¬ possible c11d6k5 := sound _ (band_left c11d6k5_check)
#print axioms c11d6k5_check
#print axioms c11d6k5_excluded

def c12d4k4 : List Cert := [shorten 12 4 99716 27222468]
theorem c12d4k4_check : (accepted c12d4k4 && Nat.beq c12d4k4.length 1) = true := by decide +kernel
theorem c12d4k4_excluded : ¬ possible c12d4k4 := sound _ (band_left c12d4k4_check)
#print axioms c12d4k4_check
#print axioms c12d4k4_excluded

def c12d6k6 : List Cert := [shorten 12 6 328442 21348730]
theorem c12d6k6_check : (accepted c12d6k6 && Nat.beq c12d6k6.length 1) = true := by decide +kernel
theorem c12d6k6_excluded : ¬ possible c12d6k6 := sound _ (band_left c12d6k6_check)
#print axioms c12d6k6_check
#print axioms c12d6k6_excluded

def c13d4k5 : List Cert := [shorten 13 5 27222468 7192878560]
theorem c13d4k5_check : (accepted c13d4k5 && Nat.beq c13d4k5.length 1) = true := by decide +kernel
theorem c13d4k5_excluded : ¬ possible c13d4k5 := sound _ (band_left c13d4k5_check)
#print axioms c13d4k5_check
#print axioms c13d4k5_excluded

def c13d8k5 : List Cert := moments 13 5 273 72127
theorem c13d8k5_check : (accepted c13d8k5 && Nat.beq c13d8k5.length 5) = true := by decide +kernel
theorem c13d8k5_excluded : ¬ possible c13d8k5 := sound _ (band_left c13d8k5_check)
#print axioms c13d8k5_check
#print axioms c13d8k5_excluded

def c14d4k6 : List Cert := [lengthCut 14 6 7192878560 1870490943624]
theorem c14d4k6_check : (accepted c14d4k6 && Nat.beq c14d4k6.length 1) = true := by decide +kernel
theorem c14d4k6_excluded : ¬ possible c14d4k6 := sound _ (band_left c14d4k6_check)
#print axioms c14d4k6_check
#print axioms c14d4k6_excluded

def c14d8k6 : List Cert := [lengthCut 14 6 72127 18756451]
theorem c14d8k6_check : (accepted c14d8k6 && Nat.beq c14d8k6.length 1) = true := by decide +kernel
theorem c14d8k6_excluded : ¬ possible c14d8k6 := sound _ (band_left c14d8k6_check)
#print axioms c14d8k6_check
#print axioms c14d8k6_excluded

def c15d4k7 : List Cert := [lengthCut 15 7 1870490943624 482601391730136]
theorem c15d4k7_check : (accepted c15d4k7 && Nat.beq c15d4k7.length 1) = true := by decide +kernel
theorem c15d4k7_excluded : ¬ possible c15d4k7 := sound _ (band_left c15d4k7_check)
#print axioms c15d4k7_check
#print axioms c15d4k7_excluded

def c15d8k7 : List Cert := [lengthCut 15 7 18756451 4839312043]
theorem c15d8k7_check : (accepted c15d8k7 && Nat.beq c15d8k7.length 1) = true := by decide +kernel
theorem c15d8k7_excluded : ¬ possible c15d8k7 := sound _ (band_left c15d8k7_check)
#print axioms c15d8k7_check
#print axioms c15d8k7_excluded

def c16d4k8 : List Cert := [shorten 16 8 482601391730136 124028557674644952]
theorem c16d4k8_check : (accepted c16d4k8 && Nat.beq c16d4k8.length 1) = true := by decide +kernel
theorem c16d4k8_excluded : ¬ possible c16d4k8 := sound _ (band_left c16d4k8_check)
#print axioms c16d4k8_check
#print axioms c16d4k8_excluded

def c16d8k8 : List Cert := [shorten 16 8 4839312043 1243703195051]
theorem c16d8k8_check : (accepted c16d8k8 && Nat.beq c16d8k8.length 1) = true := by decide +kernel
theorem c16d8k8_excluded : ¬ possible c16d8k8 := sound _ (band_left c16d8k8_check)
#print axioms c16d8k8_check
#print axioms c16d8k8_excluded

def c16d10k6 : List Cert := moments 16 6 1057 1099523
theorem c16d10k6_check : (accepted c16d10k6 && Nat.beq c16d10k6.length 7) = true := by decide +kernel
theorem c16d10k6_excluded : ¬ possible c16d10k6 := sound _ (band_left c16d10k6_check)
#print axioms c16d10k6_check
#print axioms c16d10k6_excluded

def c17d4k3 : List Cert := moments 17 3 21845 409035140
theorem c17d4k3_check : (accepted c17d4k3 && Nat.beq c17d4k3.length 1) = true := by decide +kernel
theorem c17d4k3_excluded : ¬ possible c17d4k3 := sound _ (band_left c17d4k3_check)
#print axioms c17d4k3_check
#print axioms c17d4k3_excluded

def c17d8k5 : List Cert := moments 17 5 4369 18472549
theorem c17d8k5_check : (accepted c17d8k5 && Nat.beq c17d8k5.length 4) = true := by decide +kernel
theorem c17d8k5_excluded : ¬ possible c17d8k5 := sound _ (band_left c17d8k5_check)
#print axioms c17d8k5_check
#print axioms c17d8k5_excluded

def c17d10k7 : List Cert := [lengthCut 17 7 1099523 1134768337]
theorem c17d10k7_check : (accepted c17d10k7 && Nat.beq c17d10k7.length 1) = true := by decide +kernel
theorem c17d10k7_excluded : ¬ possible c17d10k7 := sound _ (band_left c17d10k7_check)
#print axioms c17d10k7_check
#print axioms c17d10k7_excluded

def c18d4k4 : List Cert := [shorten 18 4 409035140 7148379913668]
theorem c18d4k4_check : (accepted c18d4k4 && Nat.beq c18d4k4.length 1) = true := by decide +kernel
theorem c18d4k4_excluded : ¬ possible c18d4k4 := sound _ (band_left c18d4k4_check)
#print axioms c18d4k4_check
#print axioms c18d4k4_excluded

def c18d8k6 : List Cert := [shorten 18 6 18472549 76864276389]
theorem c18d8k6_check : (accepted c18d8k6 && Nat.beq c18d8k6.length 1) = true := by decide +kernel
theorem c18d8k6_excluded : ¬ possible c18d8k6 := sound _ (band_left c18d8k6_check)
#print axioms c18d8k6_check
#print axioms c18d8k6_excluded

def c18d10k8 : List Cert := [lengthCut 18 8 1134768337 1166555200649]
theorem c18d10k8_check : (accepted c18d10k8 && Nat.beq c18d10k8.length 1) = true := by decide +kernel
theorem c18d10k8_excluded : ¬ possible c18d10k8 := sound _ (band_left c18d10k8_check)
#print axioms c18d10k8_check
#print axioms c18d10k8_excluded

def c19d4k5 : List Cert := [lengthCut 19 5 7148379913668 120896859993459828]
theorem c19d4k5_check : (accepted c19d4k5 && Nat.beq c19d4k5.length 1) = true := by decide +kernel
theorem c19d4k5_excluded : ¬ possible c19d4k5 := sound _ (band_left c19d4k5_check)
#print axioms c19d4k5_check
#print axioms c19d4k5_excluded

def c19d8k7 : List Cert := [lengthCut 19 7 76864276389 317314495079993]
theorem c19d8k7_check : (accepted c19d8k7 && Nat.beq c19d8k7.length 1) = true := by decide +kernel
theorem c19d8k7_excluded : ¬ possible c19d8k7 := sound _ (band_left c19d8k7_check)
#print axioms c19d8k7_check
#print axioms c19d8k7_excluded

def c19d10k9 : List Cert := [lengthCut 19 9 1166555200649 1196887918752761]
theorem c19d10k9_check : (accepted c19d10k9 && Nat.beq c19d10k9.length 1) = true := by decide +kernel
theorem c19d10k9_excluded : ¬ possible c19d10k9 := sound _ (band_left c19d10k9_check)
#print axioms c19d10k9_check
#print axioms c19d10k9_excluded

def c19d12k7 : List Cert := moments 19 7 4161 17177612
theorem c19d12k7_check : (accepted c19d12k7 && Nat.beq c19d12k7.length 10) = true := by decide +kernel
theorem c19d12k7_excluded : ¬ possible c19d12k7 := sound _ (band_left c19d12k7_check)
#print axioms c19d12k7_check
#print axioms c19d12k7_excluded
end SubspaceBounds.Certificates

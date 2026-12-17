import Dilation
import Probe99Data
/-!
All 99 oriented collision pairs, arbitrary block factor b>=3.
Certifies achievability and a margin of floor(b/3) for two fixed counts.
The universal lower bound on the number of counts uses the independent
enumeration of four successive phase columns (not assumed in this proof).
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace Oriented.Stretch
open Simon Simon.Stretch
def pA (x b k : Nat) := Simon.Stretch.measure x b (1*b) (2*b+k) (7*b)

theorem pA_formula (x b k : Nat) (hk : k<b) :
    pA x b k = k*score x 1 3 7 + (b-k)*score x 1 2 7 := by
  have h (j : Nat) (hj : j<b) :
      layer x b j (1*b) (2*b+k) (7*b) =
        if j<k then score x 1 3 7 else score x 1 2 7 := by
    have z (t : Nat) := offset x b t j 0 0 hj (by omega) (by decide)
    have v0 (t : Nat) := offset x b t j 1 0 hj (by omega) (by decide)
    have v1 (t : Nat) := offset x b t j 2 k hj hk (by decide)
    have v2 (t : Nat) := offset x b t j 7 0 hj (by omega) (by decide)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.not_lt_zero,ite_false] at z
    simp only [Nat.add_zero,Nat.not_lt_zero,ite_false] at v0
    simp only [Nat.add_zero,Nat.not_lt_zero,ite_false] at v2
    split <;> rename_i h
    · rw [score_eq x 1 3 7 (by decide) (by decide) (by decide),
          ← printed_eq x 0 1 3 7 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,v0,v1,v2,h,ite_true,corr24]
    · rw [score_eq x 1 2 7 (by decide) (by decide) (by decide),
          ← printed_eq x 0 1 2 7 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,v0,v1,v2,h,ite_false,corr24]
  unfold pA Simon.Stretch.measure
  rw [partition _ b k _ _ h,Nat.min_eq_left (by omega : k≤b)]
def pB (x b k : Nat) := Simon.Stretch.measure x b (2*b) (4*b) (8*b+k)

theorem pB_formula (x b k : Nat) (hk : k<b) :
    pB x b k = k*score x 2 4 9 + (b-k)*score x 2 4 8 := by
  have h (j : Nat) (hj : j<b) :
      layer x b j (2*b) (4*b) (8*b+k) =
        if j<k then score x 2 4 9 else score x 2 4 8 := by
    have z (t : Nat) := offset x b t j 0 0 hj (by omega) (by decide)
    have v0 (t : Nat) := offset x b t j 2 0 hj (by omega) (by decide)
    have v1 (t : Nat) := offset x b t j 4 0 hj (by omega) (by decide)
    have v2 (t : Nat) := offset x b t j 8 k hj hk (by decide)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.not_lt_zero,ite_false] at z
    simp only [Nat.add_zero,Nat.not_lt_zero,ite_false] at v0
    simp only [Nat.add_zero,Nat.not_lt_zero,ite_false] at v1
    split <;> rename_i h
    · rw [score_eq x 2 4 9 (by decide) (by decide) (by decide),
          ← printed_eq x 0 2 4 9 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,v0,v1,v2,h,ite_true,corr24]
    · rw [score_eq x 2 4 8 (by decide) (by decide) (by decide),
          ← printed_eq x 0 2 4 8 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,v0,v1,v2,h,ite_false,corr24]
  unfold pB Simon.Stretch.measure
  rw [partition _ b k _ _ h,Nat.min_eq_left (by omega : k≤b)]

def Safe (a b c d : Nat) : Prop :=
  (a=c ∧ b≠d) ∨ (c+1≤a ∧ d≤b+1) ∨ (a+1≤c ∧ b≤d+1)

instance (a b c d : Nat) : Decidable (Safe a b c d) := by unfold Safe; infer_instance

theorem safe_gap (a b c d e l : Nat) (hl : 2*e≤l) (h : Safe a b c d) :
    e+l*a+e*b ≤ l*c+e*d ∨ e+l*c+e*d ≤ l*a+e*b := by
  rcases h with ⟨he,hn⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · subst c
    rcases Nat.lt_or_gt_of_ne hn with h|h
    · have z := Nat.mul_le_mul_left e (show b+1≤d by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    · have z := Nat.mul_le_mul_left e (show d+1≤b by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
  · have z := Nat.mul_le_mul_left l ha
    have y := Nat.mul_le_mul_left e hb
    rw [Nat.mul_add,Nat.mul_one] at z y
    omega
  · have z := Nat.mul_le_mul_left l ha
    have y := Nat.mul_le_mul_left e hb
    rw [Nat.mul_add,Nat.mul_one] at z y
    omega

def certRow (p : Nat × Nat) : Bool :=
  decide (Safe (score p.1 1 2 7) (score p.1 1 3 7)
               (score p.2 1 2 7) (score p.2 1 3 7) ∨
          Safe (score p.1 2 4 8) (score p.1 2 4 9)
               (score p.2 2 4 8) (score p.2 2 4 9))

theorem allSafe : pairs.all certRow = true := by decide +kernel

theorem two_margin (b : Nat) (hb : 3≤b) (p : Nat × Nat) (hp : p∈pairs) :
    (pA p.1 b (b/3) + b/3 ≤ pA p.2 b (b/3) ∨
     pA p.2 b (b/3) + b/3 ≤ pA p.1 b (b/3)) ∨
    (pB p.1 b (b/3) + b/3 ≤ pB p.2 b (b/3) ∨
     pB p.2 b (b/3) + b/3 ≤ pB p.1 b (b/3)) := by
  have h := List.all_eq_true.mp allSafe p hp
  simp only [certRow,decide_eq_true_eq] at h
  have hk : b/3<b := by omega
  have hl : 2*(b/3)≤b-b/3 := by omega
  rw [pA_formula _ _ _ hk,pA_formula _ _ _ hk,pB_formula _ _ _ hk,pB_formula _ _ _ hk]
  rcases h with h|h
  · left
    have H := safe_gap _ _ _ _ _ _ hl h
    omega
  · right
    have H := safe_gap _ _ _ _ _ _ hl h
    omega

#print axioms pA_formula
#print axioms pB_formula
#print axioms safe_gap
#print axioms allSafe
#print axioms two_margin
end Oriented.Stretch


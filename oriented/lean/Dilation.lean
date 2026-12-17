import SimonProbe
/-!
One four-point measurement after uniform block repetition.
The block index of a sample t*b + j delayed by d ticks is
  ((t*b + j + 24*b - d) / b) % 24.
The count includes every t in [0,24) and every j in [0,b).
This file certifies achievability. The independent optimal margin bound
for arbitrary measurements is documented separately.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Simon.Stretch

def sample (x b t j d : Nat) :=
  printed x (((t*b+j+24*b-d)/b)%24)

def layer (x b j d f g : Nat) :=
  (List.range 24).countP fun t =>
    sample x b t j 0 && sample x b t j d &&
    sample x b t j f && sample x b t j g

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

def measure (x b d f g : Nat) := sumTo (fun j => layer x b j d f g) b

theorem offset (x b t j q e : Nat) (hj : j<b) (he : e<b) (_hq : q<24) :
    sample x b t j (q*b+e) =
      printed x ((t+24-(if j<e then q+1 else q))%24) := by
  unfold sample
  split
  · have h : (t*b+j+24*b-(q*b+e))/b = t+24-(q+1) := by
      apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, Nat.sub_mul, Nat.one_mul] <;> omega
    rw [h]
  · have h : (t*b+j+24*b-(q*b+e))/b = t+24-q := by
      apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, Nat.sub_mul, Nat.one_mul] <;> omega
    rw [h]

theorem partition (f : Nat → Nat) (n k a c : Nat)
    (h : ∀ j, j<n → f j = if j<k then a else c) :
    sumTo f n = min k n * a + (n-k)*c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih (fun i hi => h i (by omega)), h n (by omega)]
    split
    · rw [Nat.min_eq_right (by omega : n≤k), Nat.min_eq_right (by omega : n+1≤k),
          Nat.sub_eq_zero_of_le (by omega : n≤k), Nat.sub_eq_zero_of_le (by omega : n+1≤k)]
      simp [Nat.add_mul]
    · rw [Nat.min_eq_left (by omega : k≤n), Nat.min_eq_left (by omega : k≤n+1),
          show n+1-k=n-k+1 by omega, Nat.add_mul]
      simp [Nat.add_assoc]

def probe (x b k : Nat) := measure x b (2*b+k) (5*b) (8*b+k)

theorem formula (x b k : Nat) (hk : k<b) :
    probe x b k = k*score x 3 5 9 + (b-k)*score x 2 5 8 := by
  have h (j : Nat) (hj : j<b) :
      layer x b j (2*b+k) (5*b) (8*b+k) =
        if j<k then score x 3 5 9 else score x 2 5 8 := by
    have z (t : Nat) := offset x b t j 0 0 hj (by omega) (by decide)
    have v (t : Nat) := offset x b t j 5 0 hj (by omega) (by decide)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.not_lt_zero,ite_false] at z v
    have d (t : Nat) := offset x b t j 2 k hj hk (by decide)
    have g (t : Nat) := offset x b t j 8 k hj hk (by decide)
    split <;> rename_i h
    · rw [score_eq x 3 5 9 (by decide) (by decide) (by decide),
          ← printed_eq x 0 3 5 9 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,d,v,g,h,ite_true,corr24]
    · rw [score_eq x 2 5 8 (by decide) (by decide) (by decide),
          ← printed_eq x 0 2 5 8 (by decide) (by decide) (by decide) (by decide)]
      simp only [layer,z,d,v,g,h,ite_false,corr24]
  unfold probe measure
  rw [partition _ b k _ _ h,Nat.min_eq_left (by omega : k≤b)]

def coherent (p : Nat × Nat) : Bool :=
  let a := score p.1 3 5 9
  let c := score p.1 2 5 8
  let d := score p.2 3 5 9
  let f := score p.2 2 5 8
  decide ((a ≤ d ∧ c ≤ f ∧ (a<d ∨ c<f)) ∨ (d ≤ a ∧ f ≤ c ∧ (d<a ∨ f<c)))

theorem table : candidates.all coherent = true := by decide +kernel

theorem bound (k l a c d f : Nat) (h : a≤d ∧ c≤f ∧ (a<d ∨ c<f)) :
    k*a+l*c+min k l ≤ k*d+l*f := by
  have u := Nat.mul_le_mul_left k h.1
  have v := Nat.mul_le_mul_left l h.2.1
  rcases h.2.2 with s|s
  · have r := Nat.mul_le_mul_left k (show a+1≤d from s)
    rw [Nat.mul_add,Nat.mul_one] at r
    omega
  · have r := Nat.mul_le_mul_left l (show c+1≤f from s)
    rw [Nat.mul_add,Nat.mul_one] at r
    omega

theorem gap (b k : Nat) (hk : k<b) (p : Nat × Nat) (hp : p ∈ candidates) :
    probe p.1 b k + min k (b-k) ≤ probe p.2 b k ∨
    probe p.2 b k + min k (b-k) ≤ probe p.1 b k := by
  have h := List.all_eq_true.mp table p hp
  simp only [coherent,decide_eq_true_eq] at h
  rw [formula _ _ _ hk, formula _ _ _ hk]
  exact h.imp (bound _ _ _ _ _ _) (bound _ _ _ _ _ _)

theorem one_probe (b : Nat) (hb : 2≤b) :
    0 < 2*b+b/2 ∧ 2*b+b/2 < 5*b ∧ 5*b < 8*b+b/2 ∧ 8*b+b/2 < 24*b ∧
    ∀ p ∈ candidates, probe p.1 b (b/2) ≠ probe p.2 b (b/2) ∧
       (probe p.1 b (b/2) + b/2 ≤ probe p.2 b (b/2) ∨
        probe p.2 b (b/2) + b/2 ≤ probe p.1 b (b/2)) := by
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro p hp
  have h := gap b (b/2) (by omega) p hp
  omega

#print axioms offset
#print axioms formula
#print axioms table
#print axioms gap
#print axioms one_probe
end Simon.Stretch

import Weights

namespace PER.Generic
set_option maxHeartbeats 1000000

/-- One block phase shifts each quotient q whose residue e exceeds j. -/
def mask (qs es : List Nat) (j : Nat) : List Nat :=
    List.zipWith (fun q e => if j<e then q+1 else q) qs es

/-- Suffix sums are descending cut positions. -/
def cuts : List Nat → List Nat
  | [] => []
  | w::ws => (w+ws.sum)::cuts ws

theorem cuts_length (ws : List Nat) : (cuts ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [cuts,ih]

theorem cuts_bound (ws : List Nat) (e : Nat) (he : e ∈ cuts ws) :
    e ≤ ws.sum := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_cons.mp he with h|h
    · rw [h,List.sum_cons]; exact Nat.le_refl _
    · have h := ih h
      simp only [List.sum_cons]
      omega

theorem mask_no_shift (qs ws : List Nat) (j : Nat) (hl : qs.length = ws.length)
    (hj : ws.sum ≤ j) : mask qs (cuts ws) j = qs := by
  induction qs generalizing ws with
  | nil => rfl
  | cons q qs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hl' : qs.length=ws.length := by simpa using hl
      have h0 : w+ws.sum ≤ j := by simpa using hj
      have h1 : ws.sum ≤ j := by omega
      simp only [cuts,mask,List.zipWith_cons_cons,ite_eq_right (Nat.not_lt.mpr h0)]
      congr 1
      exact ih ws hl' h1

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_congr (f g : Nat → Int) (n : Nat) (h : ∀ j<n, f j = g j) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo,sumTo,ih (fun j hj => h j (by omega)),h n (by omega)]

theorem sumTo_const_tail (f : Nat → Int) (n m : Nat) (c : Int)
    (h : ∀ j, n ≤ j ∧ j < n+m → f j = c) :
    sumTo f (n+m) = sumTo f n + (m:Int)*c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,sumTo,ih (fun j hj => h j (by omega)),h (n+m) (by omega)]
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- Values after each successive carry, excluding the all-uncarried value.
    The list order of qs is the carry order; quotient order is immaterial
    for a symmetric observation. -/
def afterCarries (obs : List Nat → Int) : List Nat → List Int
  | [] => []
  | q::qs => obs ((q+1)::qs) :: afterCarries (fun ts => obs ((q+1)::ts)) qs

theorem carries_length (obs : List Nat → Int) (qs : List Nat) :
    (afterCarries obs qs).length = qs.length := by
  induction qs generalizing obs with
  | nil => rfl
  | cons q qs ih => simp [afterCarries,ih]

def phaseRow (obs : List Nat → Int) (qs : List Nat) : Int × List Int :=
    (obs qs,afterCarries obs qs)

/-- Physical phase sum is exactly the weighted carry-template sum.
    w₀ is the length of the phase before the first carry. -/
theorem phase_formula (obs : List Nat → Int) (qs ws : List Nat)
    (w₀ : Nat) (hl : qs.length=ws.length) :
    sumTo (fun j => obs (mask qs (cuts ws) j)) (w₀+ws.sum) =
      (w₀:Int)*obs qs + dot (afterCarries obs qs) ws := by
  induction qs generalizing obs ws w₀ with
  | nil =>
    have hws : ws=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst ws
    have h := sumTo_const_tail (fun j => obs (mask [] (cuts []) j)) 0 w₀ (obs []) (by intros; rfl)
    simp only [Nat.zero_add,sumTo,Int.zero_add] at h
    simpa [List.sum_nil,afterCarries,dot,mask,cuts] using h
  | cons q qs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hlen : qs.length=ws.length := by simpa using hl
      let k := w+ws.sum
      have ht :
          sumTo (fun j => obs (mask (q::qs) (cuts (w::ws)) j)) (w₀+k) =
            sumTo (fun j => obs (mask (q::qs) (cuts (w::ws)) j)) k + (w₀:Int)*obs (q::qs) := by
        rw [Nat.add_comm]
        apply sumTo_const_tail
        intro j hj
        have hm := mask_no_shift (q::qs) (w::ws) j hl (by simpa [k] using hj.1)
        rw [hm]
      have hlow :
          sumTo (fun j => obs (mask (q::qs) (cuts (w::ws)) j)) k =
            sumTo (fun j => obs ((q+1)::(mask qs (cuts ws) j))) k := by
        apply sumTo_congr
        intro j hj
        have h' : j < w+ws.sum := hj
        simp only [mask,cuts,List.zipWith_cons_cons,ite_eq_left h']
      rw [hlow, ih (fun ts => obs ((q+1)::ts)) ws w hlen] at ht
      simp only [List.sum_cons,afterCarries,dot]
      change sumTo (fun j => obs (mask (q::qs) (cuts (w::ws)) j)) (w₀+k) = _
      rw [ht]
      rw [Int.mul_comm (w:Int) (obs ((q+1)::qs))]
      omega

theorem phase_weighted (obs : List Nat → Int) (qs ws : List Nat) (b : Nat)
    (hl : qs.length=ws.length) (hs : ws.sum ≤ b) :
    sumTo (fun j => obs (mask qs (cuts ws) j)) b = weighted b (phaseRow obs qs) ws := by
  have hp := phase_formula obs qs ws (b-ws.sum) hl
  rw [Nat.sub_add_cancel hs] at hp
  simpa [weighted,phaseRow,Int.mul_comm] using hp

end PER.Generic


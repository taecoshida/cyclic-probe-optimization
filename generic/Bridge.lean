import Lower

namespace PER.Generic
set_option maxHeartbeats 2000000

/-- The uniform b-block repetition, with index read cyclically. -/
def repeatedWord (x : Word) (n b t : Nat) : Bool := x ((t%(n*b))/b)

def cycSample (x : Word) (n b t a : Nat) : Bool := repeatedWord x n b (t+n*b-a)

theorem sample_cycle (x : Word) (n b t j a : Nat) :
    sample x n b t j a = cycSample x n b (t*b+j) a := by
  simp [sample,cycSample,repeatedWord,Nat.mod_mul_left_div_self]

def indicator (p : Bool) : Int := if p then 1 else 0

theorem countP_sumTo (pred : Nat → Bool) (n : Nat) :
    ((List.range n).countP pred : Int) = sumTo (fun t => indicator (pred t)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.countP_append,Int.natCast_add,ih,sumTo]
    simp [indicator,List.countP_cons]
    split <;> rfl

theorem sumTo_append (f : Nat → Int) (n m : Nat) :
    sumTo f (n+m) = sumTo f n + sumTo (fun j => f (n+j)) m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [Nat.add_succ,sumTo,ih,sumTo]
    omega

theorem sumTo_add (f g : Nat → Int) (n : Nat) :
    sumTo (fun t => f t + g t) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo,sumTo,sumTo,ih]; omega

theorem sumTo_sub (f g : Nat → Int) (n : Nat) :
    sumTo (fun t => f t - g t) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo,sumTo,sumTo,ih]; omega

theorem sumTo_comm (f : Nat → Nat → Int) (n b : Nat) :
    sumTo (fun t => sumTo (f t) b) n = sumTo (fun j => sumTo (fun t => f t j) n) b := by
  induction n with
  | zero =>
    simp only [sumTo]
    symm
    apply sumTo_zero
    intros; rfl
  | succ n ih =>
    rw [sumTo,ih]
    have h : (fun j => sumTo (fun t => f t j) (n+1)) =
      (fun j => sumTo (fun t => f t j) n + f n j) := rfl
    rw [h,sumTo_add]

theorem sumTo_blocks (f : Nat → Int) (n b : Nat) :
    sumTo f (n*b) = sumTo (fun t => sumTo (fun j => f (t*b+j)) b) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [Nat.succ_mul,sumTo_append,ih,sumTo]

/-- Actual length-nb cyclic count, anchored at lag zero. -/
def cyclicCount (x : Word) (n b : Nat) (lags : List Nat) : Int :=
    ((List.range (n*b)).countP (fun t => cycSample x n b t 0 && lags.all (cycSample x n b t)))

def cyclicDifference (p : Pair) (n b : Nat) (lags : List Nat) : Int :=
    cyclicCount p.1 n b lags - cyclicCount p.2 n b lags

theorem cyclicCount_layers (x : Word) (n b : Nat) (lags : List Nat) :
    cyclicCount x n b lags = sumTo (fun j => layer x n b j lags) b := by
  unfold cyclicCount
  rw [countP_sumTo,sumTo_blocks,sumTo_comm]
  apply sumTo_congr
  intro j _
  unfold layer
  rw [countP_sumTo]
  apply sumTo_congr
  intro t _
  simp only [sample_cycle]
  congr 2
  apply List.all_congr rfl
  intro a
  exact (sample_cycle x n b t j a).symm

theorem physical_eq_cyclic (p : Pair) (n b : Nat) (lags : List Nat) :
    physical p n b lags = cyclicDifference p n b lags := by
  unfold physical cyclicDifference
  rw [sumTo_sub,cyclicCount_layers,cyclicCount_layers]

end PER.Generic

import Phases

namespace PER.Generic
set_option maxHeartbeats 1500000

abbrev Word := Nat → Bool
abbrev Pair := Word × Word

def sample (x : Word) (n b t j a : Nat) : Bool :=
    x (((t*b+j+n*b-a)/b)%n)

theorem sample_mask (x : Word) (n b t j q e : Nat)
    (hq : q<n) (hj : j<b) (he : e<b) :
    sample x n b t j (q*b+e) = x ((t+n-(if j<e then q+1 else q)) % n) := by
  unfold sample
  split
  · rename_i h
    let k := t+n-(q+1)
    have hk : k+1+q = t+n := by dsimp [k]; omega
    have hm := congrArg (fun a : Nat => a*b) hk
    simp only [Nat.add_mul,Nat.one_mul] at hm
    have hd : (t*b+j+n*b-(q*b+e))/b=k := by
      apply Nat.div_eq_of_lt_le
      · omega
      · simp only [Nat.add_mul,Nat.one_mul]; omega
    rw [hd]
  · rename_i h
    let k := t+n-q
    have hk : k+q = t+n := by dsimp [k]; omega
    have hm := congrArg (fun a : Nat => a*b) hk
    simp only [Nat.add_mul] at hm
    have hd : (t*b+j+n*b-(q*b+e))/b=k := by
      apply Nat.div_eq_of_lt_le
      · omega
      · simp only [Nat.add_mul,Nat.one_mul]; omega
    rw [hd]

def encode (b : Nat) (qs es : List Nat) : List Nat :=
    List.zipWith (fun q e => q*b+e) qs es

def baseCount (x : Word) (n : Nat) (qs : List Nat) : Int :=
    ((List.range n).countP (fun t => x ((t+n)%n) && qs.all (fun q => x ((t+n-q)%n))))

def layer (x : Word) (n b j : Nat) (lags : List Nat) : Int :=
    ((List.range n).countP (fun t => sample x n b t j 0 && lags.all (sample x n b t j)))

theorem all_encoded (x : Word) (n b t j : Nat) (qs es : List Nat)
    (hl : qs.length=es.length) (hq : ∀ q∈qs, q<n) (he : ∀ e∈es, e<b) (hj : j<b) :
    (encode b qs es).all (sample x n b t j) =
      (mask qs es j).all (fun q => x ((t+n-q)%n)) := by
  induction qs generalizing es with
  | nil => rfl
  | cons q qs ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      simp only [encode,mask,List.zipWith_cons_cons,List.all_cons]
      have hh := sample_mask x n b t j q e (hq q (by simp)) hj (he e (by simp))
      rw [hh]
      have ht := ih es (by simpa using hl) (fun q h => hq q (by simp [h])) (fun e h => he e (by simp [h]))
      simpa only [encode,mask] using congrArg (fun z => x ((t+n-(if j<e then q+1 else q))%n) && z) ht

theorem physical_layer (x : Word) (n b j : Nat) (qs es : List Nat)
    (hn : 0<n) (hL : qs.length=es.length)
    (hq : ∀ q∈qs, q<n) (he : ∀ e∈es, e<b) (hj : j<b) :
    layer x n b j (encode b qs es) = baseCount x n (mask qs es j) := by
  unfold layer baseCount
  congr 1
  apply List.countP_congr
  intro t _
  have h0 := sample_mask x n b t j 0 0 hn hj (by omega)
  simp at h0
  rw [h0, all_encoded x n b t j qs es hL hq he hj]
  simp

def difference (p : Pair) (n : Nat) (qs : List Nat) : Int :=
    baseCount p.1 n qs - baseCount p.2 n qs

def physical (p : Pair) (n b : Nat) (lags : List Nat) : Int :=
    sumTo (fun j => layer p.1 n b j lags - layer p.2 n b j lags) b

theorem physical_weighted (p : Pair) (n b : Nat) (qs ws : List Nat)
    (hn : 0<n) (hL : qs.length=ws.length) (hq : ∀ q∈qs, q<n) (hs : ws.sum<b) :
    physical p n b (encode b qs (cuts ws)) = weighted b (phaseRow (difference p n) qs) ws := by
  unfold physical
  rw [← phase_weighted (difference p n) qs ws b hL (by omega)]
  apply sumTo_congr
  intro j hj
  have hLC : qs.length=(cuts ws).length := by rw [cuts_length,hL]
  have he : ∀ e ∈ cuts ws, e < b := fun e he => Nat.lt_of_le_of_lt (cuts_bound ws e he) hs
  rw [physical_layer p.1 n b j qs (cuts ws) hn hLC hq he hj,
      physical_layer p.2 n b j qs (cuts ws) hn hLC hq he hj]
  rfl

end PER.Generic

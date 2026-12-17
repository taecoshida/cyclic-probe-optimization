import Bridge

namespace PER.Generic
set_option maxHeartbeats 2000000

def shiftIndex (m t a : Nat) : Nat := (t+m-a)%m

theorem shift_add_back (m t a : Nat) (ha : a≤m) :
    (shiftIndex m t a+a)%m=t%m := by
  unfold shiftIndex
  rw [Nat.mod_add_mod]
  have hh : t+m-a+a=t+m := by omega
  rw [hh]
  simp

theorem cancel_mod_add (m u v a : Nat) (ha : a≤m)
    (h : (u+a)%m=(v+a)%m) : u%m=v%m := by
  have h' := congrArg (fun z => (z+(m-a))%m) h
  change (((u+a)%m)+(m-a))%m=(((v+a)%m)+(m-a))%m at h'
  rw [Nat.mod_add_mod,Nat.mod_add_mod] at h'
  have hu : u+a+(m-a)=u+m := by omega
  have hv : v+a+(m-a)=v+m := by omega
  rw [hu,hv] at h'
  simpa using h'

theorem shift_compose (m t a q : Nat) (hm : 0<m) (ha : a≤m) (hq : q≤m) :
    shiftIndex m (shiftIndex m t a) (shiftIndex m q a)=shiftIndex m t q := by
  let s := shiftIndex m t a
  let r := shiftIndex m q a
  let u := shiftIndex m s r
  let v := shiftIndex m t q
  have hr : r≤m := Nat.le_of_lt (Nat.mod_lt _ hm)
  have hU : (u+r)%m=s%m := shift_add_back m s r hr
  have hV : (v+q)%m=t%m := shift_add_back m t q hq
  have hS : (s+a)%m=t%m := shift_add_back m t a ha
  have hR : (r+a)%m=q%m := shift_add_back m q a ha
  have hUR : (u+r+a)%m=t%m := by
    rw [← Nat.mod_add_mod (u+r) m a,hU,Nat.mod_add_mod,hS]
  have hUQ : (u+q)%m=t%m := by
    have hh : (u+r+a)%m=(u+q)%m := by
      rw [Nat.add_assoc,← Nat.add_mod_mod u (r+a) m,hR,Nat.add_mod_mod]
    rwa [hh] at hUR
  have h := cancel_mod_add m u v q hq (hUQ.trans hV.symm)
  change u=v
  have hu : u<m := Nat.mod_lt _ hm
  have hv : v<m := Nat.mod_lt _ hm
  rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at h

theorem shift_zero (m t : Nat) : shiftIndex m t 0=t%m := by simp [shiftIndex]

theorem cycSample_shift (x : Word) (n b t a q : Nat)
    (hm : 0<n*b) (ha : a<n*b) (hq : q<n*b) :
    cycSample x n b (shiftIndex (n*b) t a) (shiftIndex (n*b) q a) = cycSample x n b t q := by
  unfold cycSample repeatedWord
  change x (shiftIndex (n*b) (shiftIndex (n*b) t a) (shiftIndex (n*b) q a)/b) = x (shiftIndex (n*b) t q/b)
  rw [shift_compose _ _ _ _ hm (by omega) (by omega)]

theorem cycSample_anchor (x : Word) (n b t a : Nat) (hm : 0<n*b) :
    cycSample x n b (shiftIndex (n*b) t a) 0 = cycSample x n b t a := by
  unfold cycSample repeatedWord
  change x (shiftIndex (n*b) (shiftIndex (n*b) t a) 0/b) = x (shiftIndex (n*b) t a/b)
  rw [shift_zero,Nat.mod_eq_of_lt (show shiftIndex (n*b) t a < n*b from Nat.mod_lt _ hm)]

theorem cyclic_shift_sum (f : Nat → Int) (m s : Nat) :
    sumTo (fun t => f ((t+s)%m)) m = sumTo (fun t => f (t%m)) m := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := sumTo_append (fun t => f ((t+s)%m)) 1 m
    have h2 := sumTo_append (fun t => f ((t+s)%m)) m 1
    rw [Nat.add_comm 1 m] at h1
    rw [h2] at h1
    simp only [sumTo,Nat.zero_add,Nat.add_zero,Int.zero_add] at h1
    have h : ∀ t : Nat, (1+t+s)%m=(t+(s+1))%m := by intro t; congr 1; omega
    simp only [h] at h1
    have hm : (m+s)%m=s%m := by rw [Nat.add_comm]; simp
    rw [hm] at h1
    omega

def rawCount (x : Word) (n b : Nat) (lags : List Nat) : Int :=
    ((List.range (n*b)).countP (fun t => lags.all (cycSample x n b t)))

def normalized (m a : Nat) (lags : List Nat) : List Nat := lags.map (fun q => shiftIndex m q a)

theorem raw_eq_anchored (x : Word) (n b a : Nat) (lags : List Nat)
    (hm : 0<n*b) (ha : a<n*b) (hl : ∀ q∈lags, q<n*b) :
    rawCount x n b (a::lags) = cyclicCount x n b (normalized (n*b) a lags) := by
  unfold rawCount cyclicCount
  rw [countP_sumTo,countP_sumTo]
  let m := n*b
  let obs := fun t => indicator (cycSample x n b t 0 && (normalized m a lags).all (cycSample x n b t))
  have h : sumTo (fun t => indicator ((a::lags).all (cycSample x n b t))) m =
      sumTo (fun t => obs (shiftIndex m t a)) m := by
    apply sumTo_congr
    intro t _
    simp only [List.all_cons,obs]
    have hh : cycSample x n b (shiftIndex m t a) 0=cycSample x n b t a := cycSample_anchor x n b t a hm
    rw [hh]
    congr 2
    induction lags with
    | nil => rfl
    | cons q qs ih =>
      simp only [normalized,List.map_cons,List.all_cons]
      have he : cycSample x n b (shiftIndex m t a) (shiftIndex m q a) = cycSample x n b t q := cycSample_shift x n b t a q hm ha (hl q (by simp))
      rw [he]
      rw [ih (fun q hq => hl q (by simp [hq]))]
      rfl
  rw [h]
  change sumTo (fun t => obs (shiftIndex m t a)) m=sumTo obs m
  have hmod : ∀ t, shiftIndex m t a=(t+(m-a))%m := by
    intro t; unfold shiftIndex; congr 1; omega
  rw [show (fun t => obs (shiftIndex m t a)) = (fun t => obs ((t+(m-a))%m)) from funext (fun t => congrArg obs (hmod t))]
  rw [cyclic_shift_sum]
  apply sumTo_congr
  intro t ht
  rw [Nat.mod_eq_of_lt ht]

end PER.Generic

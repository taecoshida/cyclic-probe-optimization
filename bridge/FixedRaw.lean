import FixedBridge
import UnifiedR6
import Complete
namespace PER.Generic
set_option maxHeartbeats 2000000
theorem normalize_four_sorted (b : Nat) (lags : List Nat) (hb : 0<b)
    (hv : rawValid 24 b 3 lags) :
    ∃ a l m : Nat, Oriented.Stretch.legalN b (a,l,m) ∧
      ∀ x y, rawDifference (Simon.printed x, Simon.printed y) 24 b lags =
        (Simon.Stretch.measure x b a l m : Int) - Simon.Stretch.measure y b a l m := by
  let norm := normalizeProbe 24 b lags
  let sorted := norm.mergeSort (fun a c => decide (a≤c))
  have hnorm : validProbe 24 b 3 norm := normalize_valid 24 b 3 lags (by omega) hv
  have hp : sorted.Perm norm := List.mergeSort_perm norm _
  have hslen : sorted.length=3 := hp.length_eq.trans hnorm.1
  have hpair : sorted.Pairwise (fun a c => decide (a≤c) = true) :=
    List.pairwise_mergeSort (le := fun a c => decide (a≤c))
      (by intro a c d h1 h2; simp_all; omega)
      (by intro a c; simp; omega) norm
  have hnd : sorted.Nodup := hp.nodup_iff.mpr hnorm.2.1
  match hS : sorted with
  | [a,l,m] =>
    have hpair' : a≤l ∧ l≤m := by
      simp at hpair
      omega
    have hd : a≠l ∧ l≠m := by
      simp at hnd
      exact ⟨hnd.1.1,hnd.2⟩
    have ha := hnorm.2.2 a (hp.mem_iff.mp (by simp))
    have hm := hnorm.2.2 m (hp.mem_iff.mp (by simp))
    refine ⟨a,l,m,?_,?_⟩
    · unfold Oriented.Stretch.legalN
      simp only
      omega
    · intro x y
      let p : Pair := (Simon.printed x, Simon.printed y)
      change rawDifference p 24 b lags = _
      rw [normalized_difference p 24 b 3 lags (by omega) hv]
      change physical p 24 b norm = _
      rw [← physical_perm p 24 b [a,l,m] norm hp]
      exact physical_fixed_eq x y b a l m
  | [] => simp at hslen
  | [_] => simp at hslen
  | [_,_] => simp at hslen
  | _::_::_::_::_ => simp at hslen

theorem raw_margin_upper (b : Nat) (hb : 2≤b) (lags : List Nat)
    (hv : rawValid 24 b 3 lags) :
    ∃ p ∈ Simon.candidates,
      (rawDifference (Simon.printed p.1,Simon.printed p.2) 24 b lags).natAbs ≤ b/2 := by
  obtain ⟨a,l,m,hl,he⟩ := normalize_four_sorted b lags (by omega) hv
  unfold Oriented.Stretch.legalN at hl
  simp only at hl
  obtain ⟨p,hp,hm⟩ := (Simon.Stretch.Margin.optimalMarginComplete b hb).1 a l m
    (by omega) (by omega) (by omega)
  exact ⟨p,hp,by rw [he]; exact hm⟩
#print axioms normalize_four_sorted
#print axioms raw_margin_upper
end PER.Generic

import Simplex
import Weights
namespace PER.Generic
set_option maxHeartbeats 1000000
theorem simultaneous_weights_sharp_budget (k P b : Nat) (rows : List (Int × List Int))
    (hP : rows.length ≤ P) (hL : ∀ row ∈ rows, row.2.length = k)
    (hB : k+P+1 ≤ b) :
    ∃ ws : List Nat, ws.length = k ∧
        (∀ x ∈ ws, 1 ≤ x) ∧ ws.sum < b ∧
        ∀ row ∈ rows, supported row → weighted b row ws ≠ 0 := by
  classical
  let active := rows.attach.filter (fun r => decide (supported r.val))
  let forms : List (Affine k) := active.map (fun (r : {a // a ∈ rows}) =>
    (hL r.val r.property) ▸ (mkDelta r.val.1 (r.val.1*(b:Int)) r.val.2))
  have hfL : forms.length ≤ P := by
    simp only [forms,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    simpa using hP
  have hn : ∀ f ∈ forms, f.nz := by
    intro f hf
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hf
    have hsupport : supported r.val := by
      have h := (List.mem_filter.mp hr).2
      exact of_decide_eq_true h
    subst f
    have hl := hL r.val r.property
    have hd := delta_nonzero b r.val.1 r.val.2 (by omega) hsupport
    cases hl
    exact hd
  obtain ⟨ws,hws,hb,hbnd,hg⟩ := simplex_avoid k forms hn
  refine ⟨ws,hws,hb,by omega,?_⟩
  intro row hr hs hw
  let r : {a // a ∈ rows} := ⟨row,hr⟩
  have hactive : r ∈ active := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_attach .., by simp [r,hs]⟩
  let g : Affine k :=
    (hL row hr) ▸ (mkDelta row.1 (row.1*(b:Int)) row.2)
  have hm : g ∈ forms := List.mem_map.mpr ⟨r,hactive,rfl⟩
  have hne := hg g hm
  have he : g.eval ws = (mkDelta row.1 (row.1*(b:Int)) row.2).eval ws := by
    unfold g
    generalize hL row hr = hl
    cases hl
    rfl
  rw [he,eval_weighted b row ws (by rw [hL row hr,hws]) (by omega),hw] at hne
  contradiction
#print axioms simultaneous_weights_sharp_budget
end PER.Generic

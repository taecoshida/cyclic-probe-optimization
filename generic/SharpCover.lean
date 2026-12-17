import Cover
import SharpWeights
namespace PER.Generic
set_option maxHeartbeats 1000000
theorem realize_template_sharper (pairs : List Pair) (n b k P : Nat) (qs : List Nat)
    (hn : 0<n) (hq : validTemplate n k qs) (hP : pairs.length≤P) (hb : k+P+1≤b) :
    ∃ lags : List Nat, validProbe n b k lags ∧ ∀ p∈pairs, supports p n qs → physical p n b lags ≠ 0 := by
  let rows := pairs.map (fun p => phaseRow (difference p n) qs)
  obtain ⟨ws,hL,hw,hs,hAvoid⟩ := simultaneous_weights_sharp_budget k P b rows
    (by simpa [rows] using hP) (by
      intro row hr
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
      simpa [phaseRow,carries_length] using hq.1) hb
  apply realize_of_weights pairs n b k qs ws hn hq hL hw hs
  intro p hp h
  exact hAvoid _ (List.mem_map.mpr ⟨p,hp,rfl⟩) h

theorem template_to_probe_cover_sharper (pairs : List Pair) (n b k P : Nat) (templates : List (List Nat))
    (hn : 0<n) (hP : pairs.length≤P) (hb : k+P+1≤b)
    (hc : templateCover pairs n k templates) :
    ∃ probes : List (List Nat), probes.length=templates.length ∧ probeCover pairs n b k probes := by
  apply lift_cover pairs n b k templates _ hc
  intro qs hq
  exact realize_template_sharper pairs n b k P qs hn (hc.1 qs hq) hP hb

#print axioms realize_template_sharper
#print axioms template_to_probe_cover_sharper
end PER.Generic

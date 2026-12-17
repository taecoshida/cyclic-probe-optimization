import RawCover
import SharpStabilization
namespace PER.Generic
theorem raw_to_template_all_b (pairs : List Pair) (n b k : Nat) (probes : List (List Nat))
    (hn : 0<n) (hb : 0<b) (hc : rawCover pairs n b k probes) :
    ∃ templates : List (List Nat), templates.length=probes.length ∧ templateCover pairs n k templates := by
  obtain ⟨norm,hL,hC⟩ := raw_to_probe_cover pairs n b k probes (Nat.mul_pos hn hb) hc
  obtain ⟨templates,hL',hC'⟩ := probe_to_template_cover pairs n b k norm hn hb hC
  exact ⟨templates,hL'.trans hL,hC'⟩

/-- Full cyclic word count model; arbitrary distinct h=k+1 lags; b ≥ P+h. -/
theorem raw_stabilization_sharper (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k+P+1≤b) :
    (∃ probes, probes.length=c ∧ rawCover pairs n b k probes) ↔
    (∃ templates, templates.length=c ∧ templateCover pairs n k templates) := by
  have hm : 0<n*b := Nat.mul_pos hn (by omega)
  constructor
  · rintro ⟨probes,hl,hc⟩
    obtain ⟨templates,hL,hC⟩ := raw_to_template_all_b pairs n b k probes hn (by omega) hc
    exact ⟨templates,hL.trans hl,hC⟩
  · intro h
    obtain ⟨norm,hL,hC⟩ := (stabilization_sharper pairs n b k P c hn hP hb).2 h
    obtain ⟨raw,hL',hC'⟩ := probe_to_raw_cover pairs n b k norm hm hC
    exact ⟨raw,hL'.trans hL,hC'⟩
#print axioms raw_to_template_all_b
#print axioms raw_stabilization_sharper
end PER.Generic

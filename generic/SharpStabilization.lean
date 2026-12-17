import Lower
import SharpCover
namespace PER.Generic
/-- Improvement of stabilization: k=h-1, so k+P+1=P+h. -/
theorem stabilization_sharper (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k+P+1≤b) :
    (∃ probes, probes.length=c ∧ probeCover pairs n b k probes) ↔
    (∃ templates, templates.length=c ∧ templateCover pairs n k templates) := by
  constructor
  · rintro ⟨probes,hl,hc⟩
    obtain ⟨templates,hL,hC⟩ := probe_to_template_cover pairs n b k probes hn (by omega) hc
    exact ⟨templates,hL.trans hl,hC⟩
  · rintro ⟨templates,hl,hc⟩
    obtain ⟨probes,hL,hC⟩ := template_to_probe_cover_sharper pairs n b k P templates hn hP hb hc
    exact ⟨probes,hL.trans hl,hC⟩
#print axioms stabilization_sharper
end PER.Generic

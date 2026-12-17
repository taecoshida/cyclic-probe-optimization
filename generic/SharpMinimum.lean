import SharpRaw
import FiniteTemplates
namespace PER.Generic
theorem raw_minimum_stabilizes_sharper (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k+P+1≤b) :
    minimumSize (fun s => ∃ probes, probes.length=s ∧ rawCover pairs n b k probes) c ↔
    minimumSize (fun s => ∃ templates, templates.length=s ∧ templateCover pairs n k templates) c :=
  minimum_congr _ _ (fun s => raw_stabilization_sharper pairs n b k P s hn hP hb) c
#print axioms templateUniverse_iff
#print axioms templateUniverse_cover_iff
#print axioms raw_minimum_stabilizes
#print axioms raw_minimum_stabilizes_sharper
end PER.Generic

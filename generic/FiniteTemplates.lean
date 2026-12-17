import RawCover

namespace PER.Generic
set_option maxHeartbeats 1200000

/-- Explicit finite enumeration of every carry-ordered quotient template. -/
def templateUniverse (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap (fun q => (templateUniverse n k).map (List.cons q))

theorem templateUniverse_iff (n k : Nat) (qs : List Nat) :
    qs∈templateUniverse n k ↔ validTemplate n k qs := by
  induction k generalizing qs with
  | zero =>
    constructor
    · intro h
      have hq : qs=[] := by simpa [templateUniverse] using h
      subst qs
      simp [validTemplate]
    · intro h
      have hq : qs=[] := List.length_eq_zero_iff.mp h.1
      subst qs
      simp [templateUniverse]
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp h
      obtain ⟨rs,hrs,rfl⟩ := List.mem_map.mp hr
      have ht := (ih rs).mp hrs
      refine ⟨by simp [ht.1],?_⟩
      intro r h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_range.mp hq
      · exact ht.2 r h
    · intro h
      cases qs with
      | nil => simp [validTemplate] at h
      | cons q qs =>
        have hv : validTemplate n k qs := ⟨by simpa using h.1,fun r hr => h.2 r (by simp [hr])⟩
        apply List.mem_flatMap.mpr
        exact ⟨q,List.mem_range.mpr (h.2 q (by simp)),List.mem_map.mpr ⟨qs,(ih qs).mpr hv,rfl⟩⟩

theorem templateUniverse_cover_iff (pairs : List Pair) (n k : Nat) :
    templateCover pairs n k (templateUniverse n k) ↔
    ∃ templates, templateCover pairs n k templates := by
  constructor
  · exact fun h => ⟨_,h⟩
  · intro ⟨templates,h⟩
    refine ⟨fun qs hq => (templateUniverse_iff n k qs).mp hq,?_⟩
    intro p hp
    obtain ⟨qs,hq,hs⟩ := h.2 p hp
    exact ⟨qs,(templateUniverse_iff n k qs).mpr (h.1 qs hq),hs⟩

def minimumSize (holds : Nat → Prop) (c : Nat) : Prop := holds c ∧ ∀ d, holds d → c≤d

theorem minimum_congr (A B : Nat → Prop) (h : ∀ c, A c ↔ B c) (c : Nat) :
    minimumSize A c ↔ minimumSize B c := by
  constructor
  · intro hA
    exact ⟨(h c).mp hA.1,fun d hd => hA.2 d ((h d).mpr hd)⟩
  · intro hB
    exact ⟨(h c).mpr hB.1,fun d hd => hB.2 d ((h d).mp hd)⟩

theorem raw_minimum_stabilizes (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k*(P+1)+1≤b) :
    minimumSize (fun s => ∃ probes, probes.length=s ∧ rawCover pairs n b k probes) c ↔
    minimumSize (fun s => ∃ templates, templates.length=s ∧ templateCover pairs n k templates) c :=
  minimum_congr _ _ (fun s => raw_stabilization pairs n b k P s hn hP hb) c

end PER.Generic

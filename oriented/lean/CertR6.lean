import DataR6
import OneLower
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oriented.Stretch
open Simon

def lookupPhase6 (r a c d : Nat) : Bool :=
  lookup6 r a c d == 1 && lookup6 r ((a+1)%24) c d == 1 &&
  lookup6 r ((a+1)%24) ((c+1)%24) d == 1 && lookup6 r ((a+1)%24) ((c+1)%24) ((d+1)%24) == 1

def templateSlice6 (a : Nat) := (List.range 24).all fun c => (List.range 24).all fun d =>
  lookupPhase6 0 a c d || lookupPhase6 1 a c d
theorem certR60 : templateSlice6 0 = true := by decide +kernel
theorem certR61 : templateSlice6 1 = true := by decide +kernel
theorem certR62 : templateSlice6 2 = true := by decide +kernel
theorem certR63 : templateSlice6 3 = true := by decide +kernel
theorem certR64 : templateSlice6 4 = true := by decide +kernel
theorem certR65 : templateSlice6 5 = true := by decide +kernel
theorem certR66 : templateSlice6 6 = true := by decide +kernel
theorem certR67 : templateSlice6 7 = true := by decide +kernel
theorem certR68 : templateSlice6 8 = true := by decide +kernel
theorem certR69 : templateSlice6 9 = true := by decide +kernel
theorem certR610 : templateSlice6 10 = true := by decide +kernel
theorem certR611 : templateSlice6 11 = true := by decide +kernel
theorem certR612 : templateSlice6 12 = true := by decide +kernel
theorem certR613 : templateSlice6 13 = true := by decide +kernel
theorem certR614 : templateSlice6 14 = true := by decide +kernel
theorem certR615 : templateSlice6 15 = true := by decide +kernel
theorem certR616 : templateSlice6 16 = true := by decide +kernel
theorem certR617 : templateSlice6 17 = true := by decide +kernel
theorem certR618 : templateSlice6 18 = true := by decide +kernel
theorem certR619 : templateSlice6 19 = true := by decide +kernel
theorem certR620 : templateSlice6 20 = true := by decide +kernel
theorem certR621 : templateSlice6 21 = true := by decide +kernel
theorem certR622 : templateSlice6 22 = true := by decide +kernel
theorem certR623 : templateSlice6 23 = true := by decide +kernel

theorem certAll6 (a : Nat) (ha : a<24) : templateSlice6 a = true := by
  have H : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 20 ∨ a = 21 ∨ a = 22 ∨ a = 23 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certR60
  · exact certR61
  · exact certR62
  · exact certR63
  · exact certR64
  · exact certR65
  · exact certR66
  · exact certR67
  · exact certR68
  · exact certR69
  · exact certR610
  · exact certR611
  · exact certR612
  · exact certR613
  · exact certR614
  · exact certR615
  · exact certR616
  · exact certR617
  · exact certR618
  · exact certR619
  · exact certR620
  · exact certR621
  · exact certR622
  · exact certR623

theorem lookupPhases_ok (r a c d : Nat) (hr : r<2) (ha : a<24) (hc : c<24) (hd : d<24)
    (h : lookupPhase6 r a c d = true) : missPhases (p6row r) a c d := by
  have H (x : Nat) : (x+1)%24<24 := by omega
  simp only [lookupPhase6,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  have K0 := lookup6ok r a c d hr ha hc hd h0
  have K1 := lookup6ok r _ _ _ hr (H a) hc hd h1
  have K2 := lookup6ok r _ _ _ hr (H a) (H c) hd h2
  have K3 := lookup6ok r _ _ _ hr (H a) (H c) (H d) h3
  exact ⟨beq_iff_eq.mp K0,beq_iff_eq.mp K1,beq_iff_eq.mp K2,beq_iff_eq.mp K3⟩

theorem templateOK6 : TemplateOK := by
  intro a c d ha hc hd
  have H := List.all_eq_true.mp (certAll6 a ha) c (List.mem_range.mpr hc)
  have R := List.all_eq_true.mp H d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true] at R
  rcases R with R|R
  · exact ⟨r2,by decide,lookupPhases_ok 0 a c d (by decide) ha hc hd R⟩
  · exact ⟨r0,by decide,lookupPhases_ok 1 a c d (by decide) ha hc hd R⟩

theorem noOne6 (b : Nat) (hb : 0<b) (q : ProbeN) (hq : legalN b q) :
    ∃ p ∈ pairs, readN p.1 b q = readN p.2 b q := noOne templateOK6 b hb q hq

theorem optimalBig6 (b : Nat) (hb : 3≤b) :
    solvesN b (twoBig b) ∧ (twoBig b).length=2 ∧ ∀ qs, solvesN b qs → 2≤qs.length := optimalBig templateOK6 b hb

#print axioms templateOK6
#print axioms noOne6
#print axioms optimalBig6
end Oriented.Stretch

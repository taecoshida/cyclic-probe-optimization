import TwoCore
import OrientedStretch
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Oriented.Stretch
open Simon Simon.Stretch

def ProbeN := Nat × Nat × Nat

def legalN (b : Nat) (s : ProbeN) : Prop := 0<s.1 ∧ s.1<s.2.1 ∧ s.2.1<s.2.2 ∧ s.2.2<24*b

instance (b : Nat) (s : ProbeN) : Decidable (legalN b s) := by unfold legalN; infer_instance

def readN (x b : Nat) (s : ProbeN) := Simon.Stretch.measure x b s.1 s.2.1 s.2.2

def solvesN (b : Nat) (qs : List ProbeN) :=
  (∀ q ∈ qs, legalN b q) ∧ (∀ p ∈ pairs, ∃ q ∈ qs, readN p.1 b q ≠ readN p.2 b q)

section
variable (allSlices : ∀ n : Nat, n<48 → slice2 n = true)
include allSlices in

theorem restriction2 (l m n : Nat) (h : legalN 2 (l,m,n)) :
    ∃ u ∈ maximal2, projection2 l m n &&& u = projection2 l m n := by
  obtain ⟨hl,hm,hn,hN⟩ := h
  have H := List.all_eq_true.mp (allSlices n (by omega)) m (List.mem_range.mpr hn)
  have H' := List.all_eq_true.mp H l (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true,beq_iff_eq] at H'
  have R := H'.resolve_left (by omega)
  exact List.any_eq_true.mp R |>.imp fun u H => ⟨H.1,beq_iff_eq.mp H.2⟩

def refs2 : List (Nat × Nat) := [r2,r88,r66,r91,r94,r22,r32,r47]

theorem projection2_bits (l m n i : Nat) (hi : i<8) :
    (projection2 l m n).testBit i = ask2 (refs2[i]'(by simpa [refs2] using hi)) l m n := by
  have H : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [projection2,refs2,Nat.testBit_or,Nat.testBit_shiftLeft] <;>
    generalize ask2 r2 l m n = b0 <;>
    generalize ask2 r88 l m n = b1 <;>
    generalize ask2 r66 l m n = b2 <;>
    generalize ask2 r91 l m n = b3 <;>
    generalize ask2 r94 l m n = b4 <;>
    generalize ask2 r22 l m n = b5 <;>
    generalize ask2 r32 l m n = b6 <;>
    generalize ask2 r47 l m n = b7 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

theorem maxConflict : maximal2.all (fun u => maximal2.all (fun v => (List.range 8).any (fun i => !(u.testBit i || v.testBit i)))) = true := by decide +kernel

include allSlices in
theorem noTwo (q r : ProbeN) (hq : legalN 2 q) (hr : legalN 2 r) :
    ∃ p ∈ pairs, readN p.1 2 q = readN p.2 2 q ∧ readN p.1 2 r = readN p.2 2 r := by
  rcases q with ⟨a,b,c⟩
  rcases r with ⟨d,e,f⟩
  obtain ⟨u,hu,hU⟩ := restriction2 allSlices a b c hq
  obtain ⟨v,hv,hV⟩ := restriction2 allSlices d e f hr
  have A := List.all_eq_true.mp maxConflict u hu
  have B := List.all_eq_true.mp A v hv
  obtain ⟨i,hi,H⟩ := List.any_eq_true.mp B
  have hi' := List.mem_range.mp hi
  have H' : u.testBit i = false ∧ v.testBit i = false := by simpa using H
  have I := congrArg (fun w => w.testBit i) hU
  have J := congrArg (fun w => w.testBit i) hV
  rw [Nat.testBit_and,H'.1,Bool.and_false] at I
  rw [Nat.testBit_and,H'.2,Bool.and_false] at J
  rw [projection2_bits _ _ _ _ hi'] at I J
  let p := refs2[i]'(by simpa [refs2] using hi')
  have P : p ∈ refs2 := List.getElem_mem _
  have incl : refs2.all (fun p => pairs.contains p) = true := by decide +kernel
  have P' : p ∈ pairs := by simpa using List.all_eq_true.mp incl p P
  refine ⟨p,P',?_,?_⟩
  · change Simon.Stretch.measure p.1 2 a b c = Simon.Stretch.measure p.2 2 a b c
    have Z : ask2 p a b c = false := I.symm
    have M : fast2 p.1 a b c = fast2 p.2 a b c := by simpa [ask2] using Z
    change 0<a ∧ a<b ∧ b<c ∧ c<48 at hq
    obtain ⟨ha,hb,hc,hD⟩ := hq
    rw [← fast2_correct _ _ _ _ (by omega) (by omega) (by omega),
        ← fast2_correct _ _ _ _ (by omega) (by omega) (by omega)]
    exact M
  · change Simon.Stretch.measure p.1 2 d e f = Simon.Stretch.measure p.2 2 d e f
    have Z : ask2 p d e f = false := J.symm
    have M : fast2 p.1 d e f = fast2 p.2 d e f := by simpa [ask2] using Z
    change 0<d ∧ d<e ∧ e<f ∧ f<48 at hr
    obtain ⟨ha,hb,hc,hD⟩ := hr
    rw [← fast2_correct _ _ _ _ (by omega) (by omega) (by omega),
        ← fast2_correct _ _ _ _ (by omega) (by omega) (by omega)]
    exact M

def three2 : List ProbeN := [(2,7,21),(2,10,19),(4,11,19)]

theorem upper2check : pairs.all (fun p => three2.any (fun q => ask2 p q.1 q.2.1 q.2.2)) = true := by decide +kernel

theorem three2legal (q : ProbeN) (hq : q ∈ three2) : legalN 2 q := by
  have H : three2.all (fun q => decide (legalN 2 q)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H q hq)

theorem upper2 : solvesN 2 three2 := by
  constructor
  · exact three2legal
  · intro p hp
    obtain ⟨q,hq,H⟩ := List.any_eq_true.mp (List.all_eq_true.mp upper2check p hp)
    refine ⟨q,hq,?_⟩
    have HL : legalN 2 q := three2legal q hq
    obtain ⟨ha,hb,hc,hd⟩ := HL
    unfold readN
    rw [← fast2_correct _ _ _ _ (by omega) (by omega) (by omega),
        ← fast2_correct _ _ _ _ (by omega) (by omega) (by omega)]
    simpa [ask2] using H

theorem paddedTwo (b : Nat) (hb : 0<b) (qs : List ProbeN) (hQ : ∀ q ∈ qs, legalN b q) (h : qs.length≤2) :
    ∃ q r, legalN b q ∧ legalN b r ∧ ∀ s ∈ qs, s=q ∨ s=r := by
  cases qs with
  | nil =>
    have H : legalN b (1,2,3) := by simp [legalN]; omega
    exact ⟨(1,2,3),(1,2,3),H,H,by simp⟩
  | cons q rest =>
    have hq := hQ q (by simp)
    cases rest with
    | nil => exact ⟨q,q,hq,hq,by simp⟩
    | cons r rest =>
      have hr := hQ r (by simp)
      cases rest with
      | nil => exact ⟨q,r,hq,hr,by simp⟩
      | cons t rest => simp at h

include allSlices in
theorem lower2 (qs : List ProbeN) (h : solvesN 2 qs) : 3≤qs.length := by
  by_cases H : 3≤qs.length
  · exact H
  exfalso
  obtain ⟨q,r,hq,hr,cover⟩ := paddedTwo 2 (by decide) qs h.1 (by omega)
  obtain ⟨p,hp,Hq,Hr⟩ := noTwo allSlices q r hq hr
  obtain ⟨s,hs,Hs⟩ := h.2 p hp
  rcases cover s hs with h|h
  · subst s; exact Hs Hq
  · subst s; exact Hs Hr

include allSlices in
theorem optimal2 : solvesN 2 three2 ∧ three2.length = 3 ∧ ∀ qs, solvesN 2 qs → 3≤qs.length :=
  ⟨upper2,rfl,lower2 allSlices⟩

#print axioms optimal2
end
end Oriented.Stretch


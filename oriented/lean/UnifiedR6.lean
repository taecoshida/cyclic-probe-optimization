import CertR6
import TwoOpt
import Oriented
set_option maxHeartbeats 0
namespace Oriented.Stretch
open Simon Simon.Stretch

def anchorN (q : ProbeN) : Probe := (0,q.1,q.2.1,q.2.2)

theorem legal1 (q : ProbeN) : legalN 1 q ↔ legal (anchorN q) := by
  rcases q with ⟨l,m,n⟩
  rfl

theorem read1 (x : Nat) (q : ProbeN) (hq : legalN 1 q) : readN x 1 q = read x (anchorN q) := by
  rcases q with ⟨l,m,n⟩
  change 0<l ∧ l<m ∧ m<n ∧ n<24 at hq
  obtain ⟨hl,hm,hn,hN⟩ := hq
  have H := phase_formula x 1 l m n 0 0 0 (by omega) (by omega) hN (by decide) (by decide) (by decide)
  simp at H
  unfold readN anchorN Simon.read
  rw [Oriented.align x 0 l m n (by omega) (by omega) (by omega) hN]
  simpa using H

theorem solves1_map (qs : List ProbeN) (hs : solvesN 1 qs) : Oriented.solves99 (qs.map anchorN) := by
  constructor
  · intro s hS
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hS
    exact (legal1 q).mp (hs.1 q hq)
  · intro p hp
    obtain ⟨q,hq,H⟩ := hs.2 p hp
    exact ⟨anchorN q,List.mem_map.mpr ⟨q,hq,rfl⟩,by rw [← read1 p.1 q (hs.1 q hq),← read1 p.2 q (hs.1 q hq)]; exact H⟩

def four1 : List ProbeN := [(1,2,4),(5,6,7),(3,4,6),(4,6,8)]
theorem upper1 : solvesN 1 four1 := by
  have H : Oriented.solves99 (four1.map anchorN) := Oriented.optimal99.1
  constructor
  · intro q hq
    exact (legal1 q).mpr (H.1 _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · intro p hp
    obtain ⟨s,hs,hn⟩ := H.2 p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    have hl : legalN 1 q := (legal1 q).mpr (H.1 _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    exact ⟨q,hq,by rw [read1 p.1 q hl,read1 p.2 q hl]; exact hn⟩

theorem lower1 (qs : List ProbeN) (hs : solvesN 1 qs) : 4≤qs.length := by
  simpa using Oriented.optimal99.2 (qs.map anchorN) (solves1_map qs hs)

def optimum (b : Nat) := if b=1 then 4 else if b=2 then 3 else 2

theorem optimalAll (b : Nat) (hb : 0<b) :
    (∃ qs, solvesN b qs ∧ qs.length=optimum b) ∧ (∀ qs, solvesN b qs → optimum b≤qs.length) := by
  by_cases h1 : b=1
  · subst b
    exact ⟨⟨four1,upper1,rfl⟩,lower1⟩
  by_cases h2 : b=2
  · subst b
    exact ⟨⟨three2,optimal2Final.1,rfl⟩,optimal2Final.2.2⟩
  have h3 : 3≤b := by omega
  obtain ⟨H1,H2,H3⟩ := optimalBig6 b h3
  have h : optimum b=2 := by simp [optimum,h1,h2]
  rw [h]
  exact ⟨⟨twoBig b,H1,H2⟩,H3⟩

#print axioms optimalAll
end Oriented.Stretch


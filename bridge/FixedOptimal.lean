import FixedRaw
namespace PER.Generic
set_option maxHeartbeats 3000000
open Oriented.Stretch

def orientedRawPairs : List Pair :=
    Oriented.pairs.map (fun p => (Simon.printed p.1,Simon.printed p.2))

theorem raw_to_oriented (b : Nat) (hb : 0<b) (probes : List (List Nat))
    (hc : rawCover orientedRawPairs 24 b 3 probes) :
    ∃ qs : List ProbeN, qs.length=probes.length ∧ solvesN b qs := by
  classical
  have H (a : {s // s∈probes}) : ∃ q : ProbeN, legalN b q ∧ ∀ x y,
       rawDifference (Simon.printed x,Simon.printed y) 24 b a.val =
         (readN x b q : Int)-readN y b q := by
    obtain ⟨l,m,n,hl,he⟩ := normalize_four_sorted b a.val hb (hc.1 a.val a.property)
    exact ⟨(l,m,n),hl,he⟩
  let get := fun a : {s // s∈probes} => Classical.choose (H a)
  let qs := probes.attach.map get
  refine ⟨qs,by simp [qs],?_,?_⟩
  · intro q hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
    exact (Classical.choose_spec (H a)).1
  · intro p hp
    obtain ⟨s,hs,hne⟩ := hc.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    let a : {s // s∈probes} := ⟨s,hs⟩
    refine ⟨get a,List.mem_map.mpr ⟨a,List.mem_attach ..,rfl⟩,?_⟩
    intro he
    have h := (Classical.choose_spec (H a)).2 p.1 p.2
    change rawDifference (Simon.printed p.1,Simon.printed p.2) 24 b s =
      (readN p.1 b (get a):Int)-readN p.2 b (get a) at h
    rw [he,Int.sub_self] at h
    exact hne h

def rawProbeOf (q : ProbeN) : List Nat := [0,q.1,q.2.1,q.2.2]

theorem oriented_to_raw (b : Nat) (hb : 0<b) (qs : List ProbeN) (hc : solvesN b qs) :
    ∃ probes : List (List Nat), probes.length=qs.length ∧ rawCover orientedRawPairs 24 b 3 probes := by
  refine ⟨qs.map rawProbeOf,by simp,?_,?_⟩
  · intro s hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    rcases q with ⟨a,l,m⟩
    have hv := hc.1 (a,l,m) hq
    unfold legalN at hv
    simp only at hv
    change rawValid 24 b 3 (0::[a,l,m])
    apply anchored_raw_valid 24 b 3 [a,l,m] (by omega)
    refine ⟨rfl,?_,?_⟩
    · simp; omega
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl <;> omega
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,hne⟩ := hc.2 z hz
    refine ⟨rawProbeOf q,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
    rcases q with ⟨a,l,m⟩
    unfold rawProbeOf
    rw [anchored_raw_difference,physical_fixed_eq]
    change Simon.Stretch.measure z.1 b a l m ≠ Simon.Stretch.measure z.2 b a l m at hne
    change (Simon.Stretch.measure z.1 b a l m : Int)-Simon.Stretch.measure z.2 b a l m ≠ 0
    omega

theorem raw_optimal99_all (b : Nat) (hb : 0<b) :
    (∃ probes : List (List Nat), rawCover orientedRawPairs 24 b 3 probes ∧ probes.length=optimum b) ∧
    (∀ probes, rawCover orientedRawPairs 24 b 3 probes → optimum b≤probes.length) := by
  obtain ⟨⟨qs,hc,hl⟩,hmin⟩ := optimalAll b hb
  constructor
  · obtain ⟨probes,hL,hC⟩ := oriented_to_raw b hb qs hc
    exact ⟨probes,hC,hL.trans hl⟩
  · intro probes hC
    obtain ⟨s,hL,hS⟩ := raw_to_oriented b hb probes hC
    exact hL ▸ hmin s hS
#print axioms raw_to_oriented
#print axioms oriented_to_raw
#print axioms raw_optimal99_all
end PER.Generic

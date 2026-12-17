import Normalize

namespace PER.Generic
set_option maxHeartbeats 1500000

def rawDifference (p : Pair) (n b : Nat) (lags : List Nat) : Int :=
    rawCount p.1 n b lags - rawCount p.2 n b lags

def rawValid (n b k : Nat) (lags : List Nat) : Prop :=
    lags.length=k+1 ∧ lags.Nodup ∧ ∀ a∈lags, a<n*b

def rawCover (pairs : List Pair) (n b k : Nat) (probes : List (List Nat)) : Prop :=
    (∀ lags∈probes, rawValid n b k lags) ∧ ∀ p∈pairs, ∃ lags∈probes, rawDifference p n b lags ≠ 0

def normalizeProbe (n b : Nat) : List Nat → List Nat
  | [] => []
  | a::lags => normalized (n*b) a lags

theorem shift_injective (m a u v : Nat) (ha : a≤m) (hu : u<m) (hv : v<m)
    (h : shiftIndex m u a=shiftIndex m v a) : u=v := by
  have h' := congrArg (fun z => (z+a)%m) h
  rw [shift_add_back m u a ha,shift_add_back m v a ha,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at h'
  exact h'

theorem shift_self (m a : Nat) : shiftIndex m a a=0 := by simp [shiftIndex]

theorem normalized_nodup (m a : Nat) (lags : List Nat) (ha : a≤m)
    (hq : ∀ q∈lags, q<m) (hd : lags.Nodup) : (normalized m a lags).Nodup := by
  induction lags with
  | nil => simp [normalized]
  | cons q qs ih =>
    simp only [normalized,List.map_cons,List.nodup_cons]
    have hd' := List.nodup_cons.mp hd
    have hqs : ∀ q∈qs, q<m := fun q h => hq q (by simp [h])
    refine ⟨?_,ih hqs hd'.2⟩
    intro h
    obtain ⟨q',hq',he⟩ := List.mem_map.mp h
    have he' := shift_injective m a q' q ha (hqs q' hq') (hq q (by simp)) he
    exact hd'.1 (he' ▸ hq')

theorem normalize_valid (n b k : Nat) (lags : List Nat) (hm : 0<n*b)
    (h : rawValid n b k lags) : validProbe n b k (normalizeProbe n b lags) := by
  cases lags with
  | nil => simp [rawValid] at h
  | cons a lags =>
    have ha := h.2.2 a (by simp)
    have hl : ∀ q∈lags, q<n*b := fun q hq => h.2.2 q (by simp [hq])
    have hd := List.nodup_cons.mp h.2.1
    refine ⟨?_,normalized_nodup _ _ lags (by omega) hl hd.2,?_⟩
    · have hh := h.1
      simp only [List.length_cons] at hh
      simpa [normalizeProbe,normalized] using hh
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      refine ⟨?_,Nat.mod_lt _ hm⟩
      by_cases hz : shiftIndex (n*b) r a=0
      · have hh := shift_injective (n*b) a r a (by omega) (hl r hr) ha (hz.trans (shift_self _ _).symm)
        exact False.elim (hd.1 (hh ▸ hr))
      · omega

theorem normalized_difference (p : Pair) (n b k : Nat) (lags : List Nat)
    (hm : 0<n*b) (h : rawValid n b k lags) :
    rawDifference p n b lags=physical p n b (normalizeProbe n b lags) := by
  cases lags with
  | nil => simp [rawValid] at h
  | cons a lags =>
    have ha := h.2.2 a (by simp)
    have hl : ∀ q∈lags, q<n*b := fun q hq => h.2.2 q (by simp [hq])
    unfold rawDifference normalizeProbe
    rw [raw_eq_anchored p.1 n b a lags hm ha hl,raw_eq_anchored p.2 n b a lags hm ha hl, physical_eq_cyclic]
    rfl

theorem anchored_raw_valid (n b k : Nat) (lags : List Nat) (hm : 0<n*b)
    (h : validProbe n b k lags) : rawValid n b k (0::lags) := by
  refine ⟨?_,?_,?_⟩
  · simp [h.1]
  · exact List.nodup_cons.mpr ⟨fun hh => by have h0 := (h.2.2 0 hh).1; omega, h.2.1⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hm
    · exact (h.2.2 a ha).2

theorem anchored_raw_difference (p : Pair) (n b : Nat) (lags : List Nat) :
    rawDifference p n b (0::lags)=physical p n b lags := by
  rw [physical_eq_cyclic]
  rfl

theorem raw_to_probe_cover (pairs : List Pair) (n b k : Nat) (probes : List (List Nat))
    (hm : 0<n*b) (hc : rawCover pairs n b k probes) :
    ∃ normalizedProbes : List (List Nat), normalizedProbes.length=probes.length ∧ probeCover pairs n b k normalizedProbes := by
  refine ⟨probes.map (normalizeProbe n b),by simp,?_,?_⟩
  · intro lags hl
    obtain ⟨probe,hp,rfl⟩ := List.mem_map.mp hl
    exact normalize_valid n b k probe hm (hc.1 probe hp)
  · intro p hp
    obtain ⟨probe,hp',hne⟩ := hc.2 p hp
    refine ⟨normalizeProbe n b probe,List.mem_map.mpr ⟨probe,hp',rfl⟩,?_⟩
    rw [← normalized_difference p n b k probe hm (hc.1 probe hp')]
    exact hne

theorem probe_to_raw_cover (pairs : List Pair) (n b k : Nat) (probes : List (List Nat))
    (hm : 0<n*b) (hc : probeCover pairs n b k probes) :
    ∃ rawProbes : List (List Nat), rawProbes.length=probes.length ∧ rawCover pairs n b k rawProbes := by
  refine ⟨probes.map (List.cons 0),by simp,?_,?_⟩
  · intro lags hl
    obtain ⟨probe,hp,rfl⟩ := List.mem_map.mp hl
    exact anchored_raw_valid n b k probe hm (hc.1 probe hp)
  · intro p hp
    obtain ⟨probe,hp',hne⟩ := hc.2 p hp
    refine ⟨0::probe,List.mem_map.mpr ⟨probe,hp',rfl⟩,?_⟩
    rwa [anchored_raw_difference]

theorem raw_stabilization (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k*(P+1)+1≤b) :
    (∃ probes, probes.length=c ∧ rawCover pairs n b k probes) ↔
    (∃ templates, templates.length=c ∧ templateCover pairs n k templates) := by
  have hm : 0<n*b := Nat.mul_pos hn (by omega)
  constructor
  · rintro ⟨probes,hl,hc⟩
    obtain ⟨norm,hL,hC⟩ := raw_to_probe_cover pairs n b k probes hm hc
    exact (stabilization pairs n b k P c hn hP hb).1 ⟨norm,hL.trans hl,hC⟩
  · intro h
    obtain ⟨norm,hL,hC⟩ := (stabilization pairs n b k P c hn hP hb).2 h
    obtain ⟨raw,hL',hC'⟩ := probe_to_raw_cover pairs n b k norm hm hC
    exact ⟨raw,hL'.trans hL,hC'⟩

end PER.Generic

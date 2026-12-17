import Cover

namespace PER.Generic
set_option maxHeartbeats 1500000

theorem mask_no_carry (qs es : List Nat) (j : Nat) (hl : qs.length=es.length)
    (he : ∀ e∈es, e≤j) : mask qs es j = qs := by
  induction qs generalizing es with
  | nil => rfl
  | cons q qs ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      have hh : ¬ j<e := Nat.not_lt.mpr (he e (by simp))
      have ht := ih es (by simpa using hl) (fun e h => he e (by simp [h]))
      simp only [mask,List.zipWith_cons_cons,ite_eq_right hh]
      exact congrArg (List.cons q) ht

theorem mask_phase (obs : List Nat → Int) (qs es : List Nat) (j : Nat)
    (hl : qs.length=es.length) (hd : es.Pairwise (·≥·)) :
    obs (mask qs es j) ∈ obs qs :: afterCarries obs qs := by
  induction qs generalizing obs es with
  | nil => simp [mask,afterCarries]
  | cons q qs ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      by_cases h : j<e
      · have hm := ih (fun ts => obs ((q+1)::ts)) es (by simpa using hl) (List.pairwise_cons.mp hd).2
        have he : obs (mask (q::qs) (e::es) j) = obs ((q+1)::mask qs es j) := by
          simp [mask,h]
        rw [he]
        exact List.mem_cons_of_mem _ hm
      · have he : ∀ e'∈e::es, e'≤j := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl|he'
          · omega
          · exact Nat.le_trans ((List.pairwise_cons.mp hd).1 e' he') (by omega)
        rw [mask_no_carry (q::qs) (e::es) j hl he]
        simp

theorem sumTo_zero (f : Nat → Int) (b : Nat) (h : ∀ j<b, f j=0) : sumTo f b=0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [sumTo,ih (fun j hj => h j (by omega)),h b (by omega),Int.zero_add]

theorem nonzero_of_sumTo (f : Nat → Int) (b : Nat) (h : sumTo f b≠0) : ∃ j<b, f j≠0 := by
  classical
  by_cases h' : ∃ j<b, f j≠0
  · exact h'
  · exfalso
    apply h
    apply sumTo_zero
    intro j hj
    by_cases hz : f j=0
    · exact hz
    · exact False.elim (h' ⟨j,hj,hz⟩)

theorem ordered_probe_support (p : Pair) (n b : Nat) (qs es : List Nat)
    (hn : 0<n) (hl : qs.length=es.length) (hq : ∀ q∈qs, q<n)
    (he : ∀ e∈es, e<b) (hd : es.Pairwise (·≥·))
    (h : physical p n b (encode b qs es)≠0) : supports p n qs := by
  obtain ⟨j,hj,hj'⟩ := nonzero_of_sumTo _ b h
  rw [physical_layer p.1 n b j qs es hn hl hq he hj,physical_layer p.2 n b j qs es hn hl hq he hj] at hj'
  let d := difference p n (mask qs es j)
  have hm := mask_phase (difference p n) qs es j hl hd
  change d ∈ difference p n qs :: afterCarries (difference p n) qs at hm
  have hne : d≠0 := hj'
  rcases List.mem_cons.mp hm with h|h
  · apply Or.inl
    change difference p n qs ≠ 0
    rwa [← h]
  · exact Or.inr ⟨d,h,hne⟩

theorem layer_perm (x : Word) (n b j : Nat) (lags lags' : List Nat) (h : lags.Perm lags') :
    layer x n b j lags=layer x n b j lags' := by
  unfold layer
  congr 1
  apply List.countP_congr
  intro t _
  rw [h.all_eq]

theorem physical_perm (p : Pair) (n b : Nat) (lags lags' : List Nat) (h : lags.Perm lags') :
    physical p n b lags=physical p n b lags' := by
  unfold physical
  apply sumTo_congr
  intro j _
  rw [layer_perm p.1 n b j lags lags' h,layer_perm p.2 n b j lags lags' h]

def residues (b : Nat) (lags : List Nat) : List Nat :=
    lags.mergeSort (fun a c => decide (c%b≤a%b))

def templateOf (b : Nat) (lags : List Nat) : List Nat :=
    (residues b lags).map (· / b)

def cutsOf (b : Nat) (lags : List Nat) : List Nat :=
    (residues b lags).map (· % b)

theorem ordered_cutsOf (b : Nat) (lags : List Nat) : (cutsOf b lags).Pairwise (·≥·) := by
  unfold cutsOf residues
  rw [List.pairwise_map]
  have h := List.pairwise_mergeSort (le := fun a c => decide (c%b≤a%b)) (by
      intro a c d hc hd
      simp_all
      omega) (by
      intro a c
      simp
      omega) lags
  simpa using h

theorem encoded_div_mod (b : Nat) (lags : List Nat) :
    encode b (lags.map (· / b)) (lags.map (· % b)) = lags := by
  induction lags with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,encode,List.zipWith_cons_cons]
    have ha := Nat.div_add_mod a b
    rw [Nat.mul_comm b (a/b)] at ha
    rw [ha]
    exact congrArg (List.cons a) ih

theorem probe_to_template (n b k : Nat) (lags : List Nat) (hb : 0<b)
    (h : validProbe n b k lags) :
    validTemplate n k (templateOf b lags) := by
  have hp := List.mergeSort_perm lags (fun a c => decide (c%b≤a%b))
  refine ⟨?_,?_⟩
  · simp [templateOf,residues,h.1]
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    have ha' := hp.mem_iff.mp ha
    exact (Nat.div_lt_iff_lt_mul hb).2 (h.2.2 a ha').2

theorem physical_supports (p : Pair) (n b k : Nat) (lags : List Nat)
    (hn : 0<n) (hb : 0<b) (h : validProbe n b k lags)
    (hne : physical p n b lags≠0) : supports p n (templateOf b lags) := by
  have hp := List.mergeSort_perm lags (fun a c => decide (c%b≤a%b))
  have hperm : (encode b (templateOf b lags) (cutsOf b lags)).Perm lags := by
    unfold templateOf cutsOf
    rw [encoded_div_mod]
    exact hp
  have hw := physical_perm p n b _ _ hperm
  apply ordered_probe_support p n b (templateOf b lags) (cutsOf b lags) hn
    (by simp [templateOf,cutsOf]) (probe_to_template n b k lags hb h).2
    (by intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; exact Nat.mod_lt a hb)
    (ordered_cutsOf b lags)
  rw [hw]
  exact hne

theorem probe_to_template_cover (pairs : List Pair) (n b k : Nat) (probes : List (List Nat))
    (hn : 0<n) (hb : 0<b) (hc : probeCover pairs n b k probes) :
    ∃ templates : List (List Nat), templates.length=probes.length ∧ templateCover pairs n k templates := by
  refine ⟨probes.map (templateOf b),by simp,?_,?_⟩
  · intro qs hq
    obtain ⟨lags,hl,rfl⟩ := List.mem_map.mp hq
    exact probe_to_template n b k lags hb (hc.1 lags hl)
  · intro p hp
    obtain ⟨lags,hl,hne⟩ := hc.2 p hp
    exact ⟨templateOf b lags,List.mem_map.mpr ⟨lags,hl,rfl⟩,physical_supports p n b k lags hn hb (hc.1 lags hl) hne⟩

/-- At sufficiently large b the sets of attainable cover sizes are identical.
    Hence minima coincide if covers exist, and infeasibility also coincides. -/
theorem stabilization (pairs : List Pair) (n b k P c : Nat)
    (hn : 0<n) (hP : pairs.length≤P) (hb : k*(P+1)+1≤b) :
    (∃ probes, probes.length=c ∧ probeCover pairs n b k probes) ↔
    (∃ templates, templates.length=c ∧ templateCover pairs n k templates) := by
  constructor
  · rintro ⟨probes,hl,hc⟩
    obtain ⟨templates,hL,hC⟩ := probe_to_template_cover pairs n b k probes hn (by omega) hc
    exact ⟨templates,hL.trans hl,hC⟩
  · rintro ⟨templates,hl,hc⟩
    obtain ⟨probes,hL,hC⟩ := template_to_probe_cover pairs n b k P templates hn hP hb hc
    exact ⟨probes,hL.trans hl,hC⟩

end PER.Generic

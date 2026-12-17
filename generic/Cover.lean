import Physical

namespace PER.Generic
set_option maxHeartbeats 1500000

def validProbe (n b k : Nat) (lags : List Nat) : Prop :=
    lags.length=k ∧ lags.Nodup ∧ ∀ a∈lags, 0<a ∧ a<n*b

def validTemplate (n k : Nat) (qs : List Nat) : Prop :=
    qs.length=k ∧ ∀ q∈qs, q<n

def supports (p : Pair) (n : Nat) (qs : List Nat) : Prop :=
    supported (phaseRow (difference p n) qs)

theorem cuts_positive (ws : List Nat) (hw : ∀ w∈ws, 1≤w) : ∀ e∈cuts ws, 0<e := by
  induction ws with
  | nil => simp [cuts]
  | cons w ws ih =>
    intro e he
    rcases List.mem_cons.mp he with h|h
    · have hw' := hw w (by simp)
      omega
    · exact ih (fun w h => hw w (by simp [h])) e h

theorem cuts_nodup (ws : List Nat) (hw : ∀ w∈ws, 1≤w) : (cuts ws).Nodup := by
  induction ws with
  | nil => simp [cuts]
  | cons w ws ih =>
    simp only [cuts,List.nodup_cons]
    refine ⟨?_,ih (fun w h => hw w (by simp [h]))⟩
    intro h
    have he := cuts_bound ws _ h
    have hw' := hw w (by simp)
    omega

theorem encode_length (b : Nat) (qs es : List Nat) (h : qs.length=es.length) :
    (encode b qs es).length=qs.length := by
  simp [encode,List.length_zipWith,h]

theorem encode_mem (b : Nat) (qs es : List Nat) (a : Nat) (h : a ∈ encode b qs es) :
    ∃ q∈qs, ∃ e∈es, a=q*b+e := by
  induction qs generalizing es with
  | nil => simp [encode] at h
  | cons q qs ih =>
    cases es with
    | nil => simp [encode] at h
    | cons e es =>
      rcases List.mem_cons.mp h with h|h
      · exact ⟨q,by simp,e,by simp,h⟩
      · obtain ⟨q,hq,e,he,ha⟩ := ih es h
        exact ⟨q,by simp [hq],e,by simp [he],ha⟩

theorem encode_mod (b q e : Nat) (he : e<b) : (q*b+e)%b=e := by
  rw [Nat.mul_comm q b,Nat.mul_add_mod,Nat.mod_eq_of_lt he]

theorem encode_nodup (b : Nat) (qs es : List Nat) (he : ∀ e∈es, e<b) (hd : es.Nodup) :
    (encode b qs es).Nodup := by
  induction qs generalizing es with
  | nil => simp [encode]
  | cons q qs ih =>
    cases es with
    | nil => simp [encode]
    | cons e es =>
      simp only [encode,List.zipWith_cons_cons,List.nodup_cons]
      have hd' := List.nodup_cons.mp hd
      refine ⟨?_,ih es (fun e h => he e (by simp [h])) hd'.2⟩
      intro ha
      obtain ⟨q',_,e',he',h⟩ := encode_mem b qs es (q*b+e) ha
      have hm := congrArg (fun a : Nat => a%b) h
      rw [encode_mod b q e (he e (by simp)),encode_mod b q' e' (he e' (by simp [he']))] at hm
      exact hd'.1 (hm ▸ he')

theorem encode_valid (n b k : Nat) (qs ws : List Nat)
    (hq : validTemplate n k qs) (hL : ws.length=k) (hw : ∀ w∈ws, 1≤w) (hs : ws.sum<b) :
    validProbe n b k (encode b qs (cuts ws)) := by
  have he : ∀ e∈cuts ws, e<b := fun e h => Nat.lt_of_le_of_lt (cuts_bound ws e h) hs
  refine ⟨?_,encode_nodup b qs (cuts ws) he (cuts_nodup ws hw),?_⟩
  · rw [encode_length b qs (cuts ws) (by rw [cuts_length,hL,hq.1]),hq.1]
  · intro a ha
    obtain ⟨q,hq',e,he',ha⟩ := encode_mem b qs (cuts ws) a ha
    have hp := cuts_positive ws hw e he'
    have hmul := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (hq.2 q hq'))
    simp only [Nat.succ_mul] at hmul
    have hle := he e he'
    omega

/-- Any suitable common positive weights transfer a template to a physical probe. -/
theorem realize_of_weights (pairs : List Pair) (n b k : Nat) (qs ws : List Nat)
    (hn : 0<n) (hq : validTemplate n k qs) (hL : ws.length=k)
    (hw : ∀ w∈ws, 1≤w) (hs : ws.sum<b)
    (hAvoid : ∀ p∈pairs, supports p n qs → weighted b (phaseRow (difference p n) qs) ws ≠ 0) :
    ∃ lags : List Nat, validProbe n b k lags ∧ ∀ p∈pairs, supports p n qs → physical p n b lags ≠ 0 := by
  refine ⟨encode b qs (cuts ws),encode_valid n b k qs ws hq hL hw hs,?_⟩
  intro p hp hsup
  rw [physical_weighted p n b qs ws hn (by rw [hq.1,hL]) hq.2 hs]
  exact hAvoid p hp hsup

theorem realize_template (pairs : List Pair) (n b k P : Nat) (qs : List Nat)
    (hn : 0<n) (hq : validTemplate n k qs) (hP : pairs.length≤P) (hb : k*(P+1)+1≤b) :
    ∃ lags : List Nat, validProbe n b k lags ∧ ∀ p∈pairs, supports p n qs → physical p n b lags ≠ 0 := by
  let rows := pairs.map (fun p => phaseRow (difference p n) qs)
  obtain ⟨ws,hL,hw,hs,hAvoid⟩ := simultaneous_weights k P b rows
    (by simpa [rows] using hP) (by
      intro row hr
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
      simpa [phaseRow,carries_length] using hq.1) hb
  apply realize_of_weights pairs n b k qs ws hn hq hL (fun w h => (hw w h).1) hs
  intro p hp h
  exact hAvoid _ (List.mem_map.mpr ⟨p,hp,rfl⟩) h

def templateCover (pairs : List Pair) (n k : Nat) (templates : List (List Nat)) : Prop :=
    (∀ qs∈templates, validTemplate n k qs) ∧ ∀ p∈pairs, ∃ qs∈templates, supports p n qs

def probeCover (pairs : List Pair) (n b k : Nat) (probes : List (List Nat)) : Prop :=
    (∀ lags∈probes, validProbe n b k lags) ∧ ∀ p∈pairs, ∃ lags∈probes, physical p n b lags ≠ 0

theorem lift_cover (pairs : List Pair) (n b k : Nat) (templates : List (List Nat))
    (H : ∀ qs∈templates, ∃ lags, validProbe n b k lags ∧ ∀ p∈pairs, supports p n qs → physical p n b lags ≠ 0)
    (hc : templateCover pairs n k templates) :
    ∃ probes : List (List Nat), probes.length=templates.length ∧ probeCover pairs n b k probes := by
  classical
  let get := fun qs : {q // q∈templates} => Classical.choose (H qs.val qs.property)
  let probes := templates.attach.map get
  refine ⟨probes,by simp [probes],?_,?_⟩
  · intro lags hl
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hl
    exact (Classical.choose_spec (H qs.val qs.property)).1
  · intro p hp
    obtain ⟨qs,hq,hs⟩ := hc.2 p hp
    let q : {q // q∈templates} := ⟨qs,hq⟩
    refine ⟨get q,List.mem_map.mpr ⟨q,List.mem_attach ..,rfl⟩,?_⟩
    exact (Classical.choose_spec (H qs hq)).2 p hp hs

theorem template_to_probe_cover (pairs : List Pair) (n b k P : Nat) (templates : List (List Nat))
    (hn : 0<n) (hP : pairs.length≤P) (hb : k*(P+1)+1≤b)
    (hc : templateCover pairs n k templates) :
    ∃ probes : List (List Nat), probes.length=templates.length ∧ probeCover pairs n b k probes := by
  apply lift_cover pairs n b k templates _ hc
  intro qs hq
  exact realize_template pairs n b k P qs hn (hc.1 qs hq) hP hb

end PER.Generic

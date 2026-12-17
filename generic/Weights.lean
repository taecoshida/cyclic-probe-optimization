import Grid

namespace PER.Generic
set_option maxHeartbeats 1000000

def dot : List Int → List Nat → Int
  | d::ds, w::ws => d * (w : Int) + dot ds ws
  | _, _ => 0

def mkDelta (d₀ c : Int) : (ds : List Int) → Affine ds.length
  | [] => .constant c
  | d::ds => .more (d-d₀) (mkDelta d₀ c ds)

theorem eval_delta (d₀ c : Int) (ds : List Int) (ws : List Nat) :
    (mkDelta d₀ c ds).eval ws = c + dot (ds.map (fun d => d-d₀)) ws := by
  induction ds generalizing ws with
  | nil => simp [mkDelta,Affine.eval,dot]
  | cons d ds ih =>
    cases ws with
    | nil => simp [mkDelta,Affine.eval,dot,ih]
    | cons w ws =>
      simp only [mkDelta,Affine.eval,List.map_cons,dot,ih]
      omega

theorem dot_delta (d₀ : Int) (ds : List Int) (ws : List Nat) (hlen : ds.length = ws.length) :
    dot (ds.map (fun d => d-d₀)) ws = dot ds ws - d₀ * (ws.sum : Int) := by
  induction ds generalizing ws with
  | nil =>
    have hw : ws=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst ws
    simp [dot]
  | cons d ds ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hl : ds.length = ws.length := by simpa using hlen
      simp only [List.map_cons,dot,ih ws hl, Int.sub_mul,List.sum_cons,Int.natCast_add, Int.mul_add]
      omega

theorem delta_constant (d₀ c : Int) (ds : List Int) (hn : c≠0) :
    (mkDelta d₀ c ds).nz := by
  induction ds with
  | nil => exact hn
  | cons d ds ih => exact Or.inr ih

theorem delta_coeff (d₀ c : Int) (ds : List Int)
    (he : ∃ d ∈ ds, d≠d₀) : (mkDelta d₀ c ds).nz := by
  obtain ⟨d,hd,hne⟩ := he
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    rcases List.mem_cons.mp hd with he|ht
    · subst a
      exact Or.inl (by omega)
    · exact Or.inr (ih ht)

theorem delta_nonzero (b : Nat) (d₀ : Int) (ds : List Int) (hb : 0 < b)
    (hn : d₀ ≠ 0 ∨ ∃ d ∈ ds, d≠0) : (mkDelta d₀ (d₀*(b:Int)) ds).nz := by
  rcases hn with hz|⟨d,hd,hn⟩
  · exact delta_constant d₀ _ ds (by
      simp only [ne_eq,Int.mul_eq_zero, not_or]
      exact ⟨hz,by omega⟩)
  · by_cases hz : d₀=0
    · exact delta_coeff d₀ _ ds ⟨d,hd,by omega⟩
    · exact delta_constant d₀ _ ds (by
        simp only [ne_eq,Int.mul_eq_zero,not_or]
        exact ⟨hz,by omega⟩)

def supported (row : Int × List Int) : Prop := row.1 ≠ 0 ∨ ∃ d ∈ row.2, d≠0

def weighted (b : Nat) (row : Int × List Int) (ws : List Nat) : Int :=
    row.1 * ((b - ws.sum : Nat) : Int) + dot row.2 ws

theorem eval_weighted (b : Nat) (row : Int × List Int) (ws : List Nat)
    (hl : row.2.length = ws.length) (h : ws.sum ≤ b) :
    (mkDelta row.1 (row.1*(b:Int)) row.2).eval ws = weighted b row ws := by
  rw [eval_delta,dot_delta _ _ _ hl]
  unfold weighted
  rw [Int.ofNat_sub h,Int.mul_sub]
  omega

theorem bounded_sum (P : Nat) (ws : List Nat) (hb : ∀ x ∈ ws, x ≤ P+1) :
    ws.sum ≤ ws.length*(P+1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := hb w (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem simultaneous_weights (k P b : Nat) (rows : List (Int × List Int))
    (hP : rows.length ≤ P) (hL : ∀ row ∈ rows, row.2.length = k)
    (hB : k*(P+1)+1 ≤ b) :
    ∃ ws : List Nat, ws.length = k ∧
        (∀ x ∈ ws, 1 ≤ x ∧ x ≤ P+1) ∧ ws.sum < b ∧
        ∀ row ∈ rows, supported row → weighted b row ws ≠ 0 := by
  classical
  let active := rows.attach.filter (fun r => decide (supported r.val))
  let forms : List (Affine k) := active.map (fun (r : {a // a ∈ rows}) =>
    (hL r.val r.property) ▸ (mkDelta r.val.1 (r.val.1*(b:Int)) r.val.2))
  have hfL : forms.length ≤ P := by
    simp only [forms,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    simpa using hP
  have hn : ∀ f ∈ forms, f.nz := by
    intro f hf
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hf
    have hsupport : supported r.val := by
      have h := (List.mem_filter.mp hr).2
      exact of_decide_eq_true h
    subst f
    have hl := hL r.val r.property
    have hd := delta_nonzero b r.val.1 r.val.2 (by omega) hsupport
    cases hl
    exact hd
  obtain ⟨ws,hws,hb,hg⟩ := grid_avoid k P forms hfL hn
  have hbnd : ws.sum ≤ k*(P+1) := by
    have h := bounded_sum P ws (fun x hx => (hb x hx).2)
    rwa [hws] at h
  refine ⟨ws,hws,hb,by omega,?_⟩
  intro row hr hs hw
  let r : {a // a ∈ rows} := ⟨row,hr⟩
  have hactive : r ∈ active := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_attach .., by simp [r,hs]⟩
  let g : Affine k :=
    (hL row hr) ▸ (mkDelta row.1 (row.1*(b:Int)) row.2)
  have hm : g ∈ forms := List.mem_map.mpr ⟨r,hactive,rfl⟩
  have hne := hg g hm
  have he : g.eval ws = (mkDelta row.1 (row.1*(b:Int)) row.2).eval ws := by
    unfold g
    generalize hL row hr = hl
    cases hl
    rfl
  rw [he,eval_weighted b row ws (by rw [hL row hr,hws]) (by omega),hw] at hne
  contradiction
end PER.Generic

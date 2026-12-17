import Probe99Data
/-!
固定された99組を回転同値だけで扱う場合。下界は6組に対する1問の制約と命題論理で示す。
-/

set_option maxHeartbeats 4000000
namespace Oriented
open Simon

def asks (p : Nat × Nat) (q : Probe) := read p.1 q != read p.2 q

def solves99 (qs : List Probe) :=
  (∀ q ∈ qs, legal q) ∧ (∀ p ∈ pairs, ∃ q ∈ qs, read p.1 q ≠ read p.2 q)

def four : List Probe := [(0,1,2,4),(0,5,6,7),(0,3,4,6),(0,4,6,8)]

theorem align (x u v w z : Nat) (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ z) (hz : z < 24) :
    corr24 x u v w z = score x (v-u) (w-u) (z-u) := by
  rw [printed_eq x u v w z (by omega) (by omega) (by omega) hz,
      translate x u v w z (by omega) hu (by omega) (by omega),
      score_eq x (v-u) (w-u) (z-u) (by omega) (by omega) (by omega)]

theorem ask_align (p : Nat × Nat) (u v w z : Nat) (hu : u < v) (hv : v < w) (hw : w < z) (hz : z < 24) :
    asks p (u,v,w,z) = direct p (v-u) (w-u) (z-u) := by
  change (corr24 p.1 u v w z != corr24 p.2 u v w z) = _
  rw [align p.1 u v w z (by omega) (by omega) (by omega) hz,
      align p.2 u v w z (by omega) (by omega) (by omega) hz]
  rfl

theorem inputValidity (cert : pairs.all proper = true) (p : Nat × Nat) (hp : p ∈ pairs)
    (i : Nat) (hi : i < 24) : p.1 < 2^24 ∧ p.2 < 2^24 ∧ rotate p.1 i ≠ p.2 := by
  have h := List.all_eq_true.mp cert p hp
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,by simpa using List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)⟩

theorem witnessTriples (cert : six.all tripleCheck = true) (p : Nat × Nat) (hp : p ∈ six)
    (u v w : Nat) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < 24) :
    corr24 p.1 u v w w = corr24 p.2 u v w w := by
  have h := List.all_eq_true.mp cert p hp
  have h' := List.all_eq_true.mp h (w-u) (List.mem_range.mpr (by omega))
  have h'' := List.all_eq_true.mp h' (v-u) (List.mem_range.mpr (by omega))
  rw [align p.1 u v w w huv hvw (Nat.le_refl w) hw,align p.2 u v w w huv hvw (Nat.le_refl w) hw]
  exact beq_iff_eq.mp h''

theorem upper (cert : pairs.all upperOK = true) : solves99 four := by
  constructor
  · simp [four,legal]
  · intro p hp
    have h := List.all_eq_true.mp cert p hp
    simp only [upperOK,Bool.or_eq_true] at h
    have step (a b c : Nat) (hak : 0 < a) (hbk : a < b) (hck : b < c) (hdk : c < 24)
        (e : direct p a b c = true) : read p.1 (0,a,b,c) ≠ read p.2 (0,a,b,c) := by
      have t : asks p (0,a,b,c) = true := by
        rw [ask_align p 0 a b c hak hbk hck hdk]
        exact e
      simpa [asks] using t
    rcases h with ((h|h)|h)|h
    · exact ⟨(0,1,2,4),by simp [four],step 1 2 4 (by decide) (by decide) (by decide) (by decide) h⟩
    · exact ⟨(0,5,6,7),by simp [four],step 5 6 7 (by decide) (by decide) (by decide) (by decide) h⟩
    · exact ⟨(0,3,4,6),by simp [four],step 3 4 6 (by decide) (by decide) (by decide) (by decide) h⟩
    · exact ⟨(0,4,6,8),by simp [four],step 4 6 8 (by decide) (by decide) (by decide) (by decide) h⟩

theorem controls (cert : allNormalized = true) (q : Probe) (h : legal q) :
    allowed (asks r2 q) (asks r33 q) (asks r0 q) (asks r15 q) (asks r17 q) (asks r62 q) = true := by
  rcases q with ⟨u,v,w,z⟩
  change u < v ∧ v < w ∧ w < z ∧ z < 24 at h
  obtain ⟨hu,hv,hw,hz⟩ := h
  have h₁ := List.all_eq_true.mp cert (z-u) (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ (w-u) (List.mem_range.mpr (by omega))
  have h₃ := List.all_eq_true.mp h₂ (v-u) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq] at h₃
  simp only [ask_align _ u v w z hu hv hw hz]
  exact h₃.resolve_left (by omega)

theorem conflict (a b c d e f g h i j k l m n o p q r : Bool)
    (s : allowed a b c d e f = true) (t : allowed g h i j k l = true) (u : allowed m n o p q r = true)
    (ha : a = true ∨ g = true ∨ m = true) (hb : b = true ∨ h = true ∨ n = true)
    (hc : c = true ∨ i = true ∨ o = true) (hd : d = true ∨ j = true ∨ p = true)
    (he : e = true ∨ k = true ∨ q = true) (hf : f = true ∨ l = true ∨ r = true) : False := by
  simp [allowed] at s t u
  grind

theorem padded (qs : List Probe) (hq : ∀ q ∈ qs, legal q) (length : qs.length ≤ 3) :
    ∃ a b c, legal a ∧ legal b ∧ legal c ∧ ∀ q ∈ qs, q = a ∨ q = b ∨ q = c := by
  cases qs with
  | nil =>
    have hqA : legal qA := by simp [legal,qA]
    exact ⟨qA,qA,qA,hqA,hqA,hqA,by simp⟩
  | cons a xs =>
    have ha := hq a (by simp)
    cases xs with
    | nil => exact ⟨a,a,a,ha,ha,ha,by simp⟩
    | cons b ys =>
      have hb := hq b (by simp)
      cases ys with
      | nil => exact ⟨a,b,b,ha,hb,hb,by simp⟩
      | cons c zs =>
        have hc := hq c (by simp)
        have hz : zs = [] := by
          cases zs with
          | nil => rfl
          | cons d ws => simp at length
        subst zs
        exact ⟨a,b,c,ha,hb,hc,by simp⟩

theorem lower (cert : allNormalized = true) (incl : allSix = true) (qs : List Probe)
    (solved : solves99 qs) : 4 ≤ qs.length := by
  by_cases ok : 4 ≤ qs.length
  · exact ok
  obtain ⟨a,b,c,ha,hb,hc,mem⟩ := padded qs solved.1 (by omega)
  have cover (p : Nat × Nat) (hp : p ∈ six) : asks p a = true ∨ asks p b = true ∨ asks p c = true := by
    have hp' : p ∈ pairs := by simpa using List.all_eq_true.mp incl p hp
    obtain ⟨s,hs,hn⟩ := solved.2 p hp'
    have hz : asks p s = true := by simpa [asks] using hn
    rcases mem s hs with h|h|h
    · exact Or.inl (h ▸ hz)
    · exact Or.inr (Or.inl (h ▸ hz))
    · exact Or.inr (Or.inr (h ▸ hz))
  exact False.elim (conflict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (controls cert a ha) (controls cert b hb) (controls cert c hc)
    (cover r2 (by decide)) (cover r33 (by decide)) (cover r0 (by decide))
    (cover r15 (by decide)) (cover r17 (by decide)) (cover r62 (by decide)))

theorem optimal99 : solves99 four ∧ ∀ qs, solves99 qs → 4 ≤ qs.length :=
  ⟨upper upperCheck,lower lowerCheck listCheck.2.2⟩

theorem triplesSix (p : Nat × Nat) (hp : p ∈ six)
    (u v w : Nat) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < 24) :
    corr24 p.1 u v w w = corr24 p.2 u v w w :=
  witnessTriples sixCheck p hp u v w huv hvw hw

theorem not_rotation (p : Nat × Nat) (hp : p ∈ pairs) (i : Nat) (hi : i < 24) :
    rotate p.1 i ≠ p.2 :=
  (inputValidity legalInputs p hp i hi).2.2

#print axioms conflict
#print axioms optimal99
#print axioms triplesSix
#print axioms not_rotation
end Oriented

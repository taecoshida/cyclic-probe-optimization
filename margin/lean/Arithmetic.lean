import Dilation
namespace Simon.Stretch.Margin
set_option maxHeartbeats 5000000
structure V where
  a : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq, Repr
structure W where
  a : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq

def total (w : W) := w.a + w.c + w.d + w.e
def dot (w : W) (v : V) : Int :=
  (w.a:Int)*v.a + (w.c:Int)*v.c + (w.d:Int)*v.d + (w.e:Int)*v.e
def absDot (w : W) (v : V) := (dot w v).natAbs
def ab (w : W) (v : V) :=
  w.a * v.a.natAbs + w.c * v.c.natAbs + w.d * v.d.natAbs + w.e * v.e.natAbs
def small (v : V) : Prop :=
  v.a.natAbs ≤ 1 ∧ v.c.natAbs ≤ 1 ∧ v.d.natAbs ≤ 1 ∧ v.e.natAbs ≤ 1
def disjoint (v u : V) : Prop :=
  v.a.natAbs + u.a.natAbs ≤ 1 ∧ v.c.natAbs + u.c.natAbs ≤ 1 ∧ v.d.natAbs + u.d.natAbs ≤ 1 ∧ v.e.natAbs + u.e.natAbs ≤ 1

instance (v:V) : Decidable (small v) := inferInstanceAs (Decidable (_∧_))
instance (v u:V) : Decidable (disjoint v u) := inferInstanceAs (Decidable (_∧_))

theorem triangle (w : W) (v : V) : absDot w v ≤ ab w v := by
  unfold absDot dot ab
  have h1 := Int.natAbs_add_le (((w.a:Int)*v.a)+((w.c:Int)*v.c)+((w.d:Int)*v.d)) ((w.e:Int)*v.e)
  have h2 := Int.natAbs_add_le (((w.a:Int)*v.a)+((w.c:Int)*v.c)) ((w.d:Int)*v.d)
  have h3 := Int.natAbs_add_le ((w.a:Int)*v.a) ((w.c:Int)*v.c)
  simp [Int.natAbs_mul] at h1 h2 h3
  omega

theorem pairBound (w:W) (v u:V) (h:disjoint v u) :
    absDot w v ≤ total w / 2 ∨ absDot w u ≤ total w / 2 := by
  rcases h with ⟨ha,hc,hd,he⟩
  have h1 := Nat.mul_le_mul_left w.a ha
  have h2 := Nat.mul_le_mul_left w.c hc
  have h3 := Nat.mul_le_mul_left w.d hd
  have h4 := Nat.mul_le_mul_left w.e he
  simp only [Nat.mul_add,Nat.mul_one] at h1 h2 h3 h4
  have qa := triangle w v
  have qc := triangle w u
  unfold ab at qa qc
  unfold total
  omega

theorem zeroBound (w:W) (v:V) (hv:v=⟨0,0,0,0⟩) : absDot w v ≤ total w / 2 := by
  subst v
  simp [absDot,dot]

def omissionA (v:V) := small v ∧ v.a=0
def omissionC (v:V) := small v ∧ v.c=0
def omissionD (v:V) := small v ∧ v.d=0
def omissionE (v:V) := small v ∧ v.e=0

instance (v:V) : Decidable (omissionA v) := inferInstanceAs (Decidable (_∧_))
instance (v:V) : Decidable (omissionC v) := inferInstanceAs (Decidable (_∧_))
instance (v:V) : Decidable (omissionD v) := inferInstanceAs (Decidable (_∧_))
instance (v:V) : Decidable (omissionE v) := inferInstanceAs (Decidable (_∧_))

theorem omitA (w:W) (v:V) (h:omissionA v) (hw:total w / 2 < w.a) :
    absDot w v ≤ total w / 2 := by
  rcases h with ⟨⟨ha,hc,hd,he⟩,h0⟩
  have h2:= Nat.mul_le_mul_left w.c hc
  have h3:= Nat.mul_le_mul_left w.d hd
  have h4:= Nat.mul_le_mul_left w.e he
  simp only [Nat.mul_one] at h2 h3 h4
  have hb := triangle w v
  simp [ab,h0] at hb
  unfold total at hw ⊢
  omega

theorem omitC (w:W) (v:V) (h:omissionC v) (hw:total w / 2 < w.c) :
    absDot w v ≤ total w / 2 := by
  rcases h with ⟨⟨ha,hc,hd,he⟩,h0⟩
  have h1:= Nat.mul_le_mul_left w.a ha
  have h3:= Nat.mul_le_mul_left w.d hd
  have h4:= Nat.mul_le_mul_left w.e he
  simp only [Nat.mul_one] at h1 h3 h4
  have hb := triangle w v
  simp [ab,h0] at hb
  unfold total at hw ⊢
  omega

theorem omitD (w:W) (v:V) (h:omissionD v) (hw:total w / 2 < w.d) :
    absDot w v ≤ total w / 2 := by
  rcases h with ⟨⟨ha,hc,hd,he⟩,h0⟩
  have h1:= Nat.mul_le_mul_left w.a ha
  have h2:= Nat.mul_le_mul_left w.c hc
  have h4:= Nat.mul_le_mul_left w.e he
  simp only [Nat.mul_one] at h1 h2 h4
  have hb := triangle w v
  simp [ab,h0] at hb
  unfold total at hw ⊢
  omega

theorem omitE (w:W) (v:V) (h:omissionE v) (hw:total w / 2 < w.e) :
    absDot w v ≤ total w / 2 := by
  rcases h with ⟨⟨ha,hc,hd,he⟩,h0⟩
  have h1:= Nat.mul_le_mul_left w.a ha
  have h2:= Nat.mul_le_mul_left w.c hc
  have h3:= Nat.mul_le_mul_left w.d hd
  simp only [Nat.mul_one] at h1 h2 h3
  have hb := triangle w v
  simp [ab,h0] at hb
  unfold total at hw ⊢
  omega

def signedRows : List V := [⟨-1,0,0,0⟩, ⟨-1,0,0,1⟩, ⟨-1,0,1,0⟩, ⟨-1,1,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,-1,0,1⟩, ⟨0,-1,1,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,-1,1⟩, ⟨0,0,0,-1⟩, ⟨0,0,0,0⟩, ⟨0,0,0,1⟩, ⟨0,0,1,-1⟩, ⟨0,0,1,0⟩, ⟨0,1,-1,0⟩, ⟨0,1,0,-1⟩, ⟨0,1,0,0⟩, ⟨1,-1,0,0⟩, ⟨1,0,-1,0⟩, ⟨1,0,0,-1⟩, ⟨1,0,0,0⟩]
def signed (v:V) := v ∈ signedRows
instance (v:V) : Decidable (signed v) := inferInstanceAs (Decidable (v ∈ signedRows))
theorem signedBound (w:W) (v:V) (h:signed v) (ha:w.a≤total w/2) (hc:w.c≤total w/2) (hd:w.d≤total w/2) (he:w.e≤total w/2) : absDot w v ≤ total w/2 := by
  simp only [signed,signedRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    subst v
    simp [absDot,dot] <;> omega

#print axioms pairBound
#print axioms signedBound
#print axioms omitA
#print axioms omitC
#print axioms omitD
#print axioms omitE
end Simon.Stretch.Margin

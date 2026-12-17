import Dilation
namespace Simon.Stretch.Margin
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
abbrev Triple := Nat × Nat × Nat

def code (a c d : Nat) := a*576+c*24+d
def decode (q : Nat) : Triple := (q/576,q/24%24,q%24)
theorem decode_code (a c d : Nat) (_ha:a<24) (hc:c<24) (hd:d<24) :
    decode (code a c d)=(a,c,d) := by
  unfold code decode
  congr 2 <;> omega

theorem perm12 (x a c d : Nat) : score x a c d=score x c a d := by
  unfold score mask
  congr 1
  ac_rfl

theorem perm23 (x a c d : Nat) : score x a c d=score x a d c := by
  unfold score mask
  congr 1
  ac_rfl

def sortCode (a c d : Nat) :=
  if a≤c then
    if c≤d then code a c d
    else if a≤d then code a d c
    else code d a c
  else if a≤d then code c a d
  else if c≤d then code c d a
  else code d c a

def sscore (x q : Nat) := score x (decode q).1 (decode q).2.1 (decode q).2.2

theorem sscore_sort (x a c d : Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    sscore x (sortCode a c d)=score x a c d := by
  unfold sortCode sscore
  split <;> split
  · simp [decode_code a c d ha hc hd]
  · split
    · simp [decode_code a d c ha hd hc,perm23 x a d c]
    · simp [decode_code d a c hd ha hc,perm12 x d a c,perm23 x a d c]
  · simp [decode_code c a d hc ha hd,perm12 x c a d]
  · split
    · simp [decode_code c d a hc hd ha,perm23 x c d a,perm12 x c a d]
    · simp [decode_code d c a hd hc ha,perm12 x d c a,perm23 x c d a,perm12 x c a d]

theorem sort_decode (a c d : Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    let t:=decode (sortCode a c d); t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ t.2.2<24 := by
  unfold sortCode
  split <;> split
  · simp [decode_code a c d ha hc hd] <;> omega
  · split
    · simp [decode_code a d c ha hd hc] <;> omega
    · simp [decode_code d a c hd ha hc] <;> omega
  · simp [decode_code c a d hc ha hd] <;> omega
  · split
    · simp [decode_code c d a hc hd ha] <;> omega
    · simp [decode_code d c a hd hc ha] <;> omega

def sh (v a : Nat) := (v+24-a)%24

-- Shift the anchor from 0 to one of the three other points.
theorem changeAnchor (x a c d : Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    score x a c d=score x (sh 0 a) (sh c a) (sh d a) := by
  have h1 (v:Nat) : sh v a<24 := by unfold sh <;> omega
  rw [score_eq x a c d ha hc hd,score_eq x _ _ _ (h1 _) (h1 _) (h1 _)]
  let f := hit x 0 (sh 0 a) (sh c a) (sh d a)
  have heq : ((List.range 24).map (fun i => (i+a)%24)).countP f = (List.range 24).countP f := by
    rw [mapping ⟨a,ha⟩, List.countP_append,Nat.add_comm,← List.countP_append,List.take_append_drop]
  change (List.range 24).countP (hit x 0 a c d) = (List.range 24).countP f
  rw [← heq,List.countP_map]
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hm (v:Nat) (hv:v<24) : (((i+a)%24)+sh v a)%24 = (i+v)%24 := by
    rw [sh,Nat.mod_add_mod,Nat.add_mod_mod]
    have e : i+a+(v+24-a)=i+v+24 := by omega
    rw [e]
    omega
  simp only [Function.comp_apply,f,hit,atBit,Nat.add_zero,Nat.mod_mod,hm 0 (by decide),hm c hc,hm d hd]
  rw [Bool.and_comm (x.testBit (i % 24)) (x.testBit ((i + a) % 24))]

def canonCode (a c d : Nat) :=
    min (min (sortCode a c d) (sortCode (sh 0 a) (sh c a) (sh d a)))
      (min (sortCode (sh 0 c) (sh a c) (sh d c)) (sortCode (sh 0 d) (sh a d) (sh c d)))

theorem canonical (x a c d : Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    sscore x (canonCode a c d)=score x a c d := by
  have h1 (v w:Nat) : sh v w<24 := by unfold sh <;> omega
  have h2 : score x c a d=score x a c d := perm12 x c a d
  have h3 : score x d a c=score x a c d := by rw [perm12 x d a c,perm23 x a d c]
  have hmin {i j v : Nat} (hi:sscore x i=v) (hj:sscore x j=v) : sscore x (min i j)=v := by
    by_cases h:i≤j
    · rw [Nat.min_eq_left h,hi]
    · rw [Nat.min_eq_right (by omega : j≤i),hj]
  have hbase := sscore_sort x a c d ha hc hd
  have hA := sscore_sort x (sh 0 a) (sh c a) (sh d a) (h1 _ _) (h1 _ _) (h1 _ _)
  have hC := sscore_sort x (sh 0 c) (sh a c) (sh d c) (h1 _ _) (h1 _ _) (h1 _ _)
  have hD := sscore_sort x (sh 0 d) (sh a d) (sh c d) (h1 _ _) (h1 _ _) (h1 _ _)
  rw [← changeAnchor x a c d ha hc hd] at hA
  rw [← changeAnchor x c a d hc ha hd,h2] at hC
  rw [← changeAnchor x d a c hd ha hc,h3] at hD
  exact hmin (hmin hbase hA) (hmin hC hD)

theorem canonical_decode (a c d : Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    let t:=decode (canonCode a c d); t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ t.2.2<24 := by
  have h1 (v w:Nat) : sh v w<24 := by unfold sh; omega
  let good := fun q => let t:=decode q; t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ t.2.2<24
  have hmin {i j : Nat} (hi:good i) (hj:good j) : good (min i j) := by
    by_cases h:i≤j
    · rw [Nat.min_eq_left h]; exact hi
    · rw [Nat.min_eq_right (by omega : j≤i)]; exact hj
  exact hmin (hmin (sort_decode a c d ha hc hd) (sort_decode _ _ _ (h1 _ _) (h1 _ _) (h1 _ _)))
    (hmin (sort_decode _ _ _ (h1 _ _) (h1 _ _) (h1 _ _)) (sort_decode _ _ _ (h1 _ _) (h1 _ _) (h1 _ _)))

#print axioms canonical
#print axioms canonical_decode
end Simon.Stretch.Margin

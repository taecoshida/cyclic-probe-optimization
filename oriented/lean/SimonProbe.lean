import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
/-!
PER-005  Simon の固定された24組を区別する4点配置の最少数。
Lean 4.37.0 と Std だけを使用。数値検査もカーネルで還元する。
入力は Jan Simon, Reconstructing Colourings of Finite Groups,
Example 3.15, pp.108–111 の P.1–P.6 に対応する転記。
左端の数字が時刻 0。個々の組の左右は独立に反転できる。
「すべての長さ24の衝突がこのリストに尽きる」とは仮定も証明もしない。
-/
namespace Simon
def p1 := (0b000000010100111111101011,0b000001000010111110111101)
def p2 := (0b000000101100111111010011,0b000001001000111110110111)
def p3 := (0b000001010100111110101011,0b000010100010111101011101)
def p4 := (0b000010011000111101100111,0b000011000100111100111011)
def p5 := (0b000010101100111101010011,0b000100101000111011010111)
def p6 := (0b000100110100111011001011,0b000101101100111010010011)

-- 24桁を2回並べる。下位24ビットだけを見ると右シフトは巡回移動となる。
def dup (x : Nat) :=
  let u := x % 2^24
  u ||| (u <<< 24)
def mask (x a b c : Nat) :=
  let y := dup x
  y &&& (y >>> a) &&& (y >>> b) &&& (y >>> c)
def count (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count m k + (m.testBit k).toNat
def score (x a b c : Nat) := count (mask x a b c) 24
def misses (p : Nat × Nat) (a b c : Nat) :=
  score p.1 a b c == score p.2 a b c

-- 下界には P.2、P.3、P.6 だけで十分。0<a<b<c<24 を列挙する。
def lower (a b c : Nat) := misses p2 a b c || misses p3 a b c || misses p6 a b c
def check (n : Nat) := (List.range n).all fun c =>
  (List.range c).all fun b => (List.range b).all fun a => a == 0 || lower a b c


def basic := [p1,p2,p3,p4,p5,p6]
def revAux (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * revAux x k + (x.testBit k).toNat
def rev24 (x : Nat) := revAux x 24
def variants (p : Nat × Nat) :=
  let x := p.1
  let y := p.2
  [(x,y),(x,rev24 y),(rev24 x,y),(rev24 x,rev24 y)]
def candidates := basic.flatMap variants
def words := basic.flatMap fun p => [p.1,p.2,rev24 p.1,rev24 p.2]
def rotate (x i : Nat) := (dup x >>> i) % 2^24
def valid (x : Nat) :=
  x < 2^24 && (List.range 24).all (fun i =>
    (rev24 x).testBit i == x.testBit (23-i))
def nontrivialShifts (x : Nat) :=
  (List.range 24).all fun i => i == 0 || !(words.contains (rotate x i))
def both (p : Nat × Nat) := !(misses p 1 2 3) || !(misses p 1 6 7)
theorem upperTest : candidates.all both = true := by decide +kernel
theorem distinct : candidates.length = 24 ∧ candidates.Nodup ∧ words.length = 24 ∧ words.Nodup := by decide +kernel
theorem checks : words.all valid = true ∧ words.all nontrivialShifts = true := by decide +kernel
theorem base_subset : p2 ∈ candidates ∧ p3 ∈ candidates ∧ p6 ∈ candidates := by decide +kernel
#print axioms upperTest
#print axioms distinct
#print axioms checks

-- corr24 は印刷順で t=0,...,23 を直接数える定義。corr はビット順の同じ式。
def atBit (x i : Nat) := x.testBit (i%24)
def hit (x u v w z i : Nat) :=
  atBit x (i+u) && atBit x (i+v) && atBit x (i+w) && atBit x (i+z)
def corr (x u v w z : Nat) := (List.range 24).countP (hit x u v w z)
def printed (x t : Nat) := x.testBit (23-t)
def corr24 (x u v w z : Nat) :=
  (List.range 24).countP fun t =>
    printed x ((t+24-u)%24) && printed x ((t+24-v)%24) &&
    printed x ((t+24-w)%24) && printed x ((t+24-z)%24)
theorem bitDup (x i : Nat) (h : i < 48) : (dup x).testBit i = atBit x i := by
  simp only [dup, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, atBit]
  by_cases hi : i < 24
  · simp [hi, Nat.mod_eq_of_lt hi, show ¬ i ≥ 24 by omega]
  · have hi' : i%24 = i-24 := by omega
    simp [hi,hi',show i ≥ 24 by omega,show i-24 < 24 by omega]
theorem bitPrinted (x i a : Nat) (hi : i < 24) (ha : a < 24) :
    atBit x (i+a) = printed x ((23-i+24-a)%24) := by
  unfold atBit printed
  congr 1
  omega
theorem printed_eq (x u v w z : Nat) (hu : u < 24) (hv : v < 24) (hw : w < 24) (hz : z < 24) :
    corr24 x u v w z = corr x u v w z := by
  have hre : (List.range 24).reverse = (List.range 24).map (fun i => 23-i) := by decide +kernel
  unfold corr24
  rw [← List.countP_reverse, hre, List.countP_map]
  apply List.countP_congr
  intro i h
  have hi := List.mem_range.mp h
  simp only [Function.comp_apply, hit, bitPrinted x i u hi hu, bitPrinted x i v hi hv,
    bitPrinted x i w hi hw, bitPrinted x i z hi hz]
theorem count_eq (m n : Nat) : count m n = (List.range n).countP m.testBit := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [count,ih,List.range_succ,List.countP_append]
    cases h : m.testBit k <;> simp [h]
theorem score_eq (x a b c : Nat) (ha : a < 24) (hb : b < 24) (hc : c < 24) :
    score x a b c = corr x 0 a b c := by
  unfold score corr
  rw [count_eq]
  apply List.countP_congr
  intro i h
  have hi := List.mem_range.mp h
  simp only [mask, Nat.testBit_and, Nat.testBit_shiftRight,hit, Nat.add_zero,
    bitDup x i (by omega), bitDup x (i+a) (by omega), bitDup x (i+b) (by omega),
    bitDup x (i+c) (by omega), Nat.add_comm a i, Nat.add_comm b i, Nat.add_comm c i]
theorem mapping (u : Fin 24) :
    (List.range 24).map (fun i => (i+u.val)%24) =
    (List.range 24).drop u.val ++ (List.range 24).take u.val := by
  revert u
  decide +kernel
theorem translate (x u v w z : Nat) (hu : u < 24) (huv : u ≤ v) (huw : u ≤ w) (huz : u ≤ z) :
    corr x u v w z = corr x 0 (v-u) (w-u) (z-u) := by
  let f := hit x 0 (v-u) (w-u) (z-u)
  have heq : ((List.range 24).map (fun i => (i+u)%24)).countP f = (List.range 24).countP f := by
    rw [mapping ⟨u,hu⟩, List.countP_append,Nat.add_comm,← List.countP_append,List.take_append_drop]
  change _ = (List.range 24).countP f
  rw [← heq,List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply,f,hit,atBit,Nat.add_zero,Nat.mod_mod,Nat.mod_add_mod,
             Nat.add_assoc, Nat.add_sub_of_le huv, Nat.add_sub_of_le huw, Nat.add_sub_of_le huz]

def separated (p : Nat × Nat) :=
  words.contains p.1 && words.contains p.2 &&
  (List.range 24).all fun i => rotate p.1 i != p.2 && rotate (rev24 p.1) i != p.2

theorem sepTest : candidates.all separated = true := by decide +kernel

theorem rotations (x i t : Nat) (hi : i < 24) (ht : t < 24) :
    printed (rotate x i) t = printed x ((t+24-i)%24) := by
  change (rotate x i).testBit (23-t) = _
  simp only [rotate,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
     decide_eq_true (show 23-t < 24 by omega),Bool.true_and]
  rw [bitDup x (i+(23-t)) (by omega),Nat.add_comm,
      bitPrinted x (23-t) i (by omega) hi,
      show 23-(23-t)=t by omega]

theorem reflected (x : Nat) (hx : x ∈ words) (t : Nat) (ht : t < 24) :
    printed (rev24 x) t = printed x (23-t) := by
  have hi := List.all_eq_true.mp checks.1 x hx
  simp only [valid,Bool.and_eq_true] at hi
  have hv := List.all_eq_true.mp hi.2 (23-t) (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp hv

theorem not_dihedral (p : Nat × Nat) (hp : p ∈ candidates) (i : Nat) (hi : i < 24) :
    rotate p.1 i ≠ p.2 ∧ rotate (rev24 p.1) i ≠ p.2 := by
  have h := List.all_eq_true.mp sepTest p hp
  simp only [separated,Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  simpa using h'

abbrev Probe := Nat × Nat × Nat × Nat
-- 配置は異なる4点の集合を昇順に表現する。solves は入力によらず固定したリスト。
def legal (q : Probe) :=
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 < 24
def read (x : Nat) (q : Probe) := corr24 x q.1 q.2.1 q.2.2.1 q.2.2.2
def solves (qs : List Probe) :=
  (∀ q ∈ qs, legal q) ∧
  (∀ p ∈ candidates, ∃ q ∈ qs, read p.1 q ≠ read p.2 q)
def qA : Probe := (0,1,2,3)
def qB : Probe := (0,1,6,7)

theorem upper : solves [qA,qB] := by
  have ea (x : Nat) : read x qA = score x 1 2 3 := by
    change corr24 x 0 1 2 3 = _
    rw [printed_eq x 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
        score_eq x 1 2 3 (by decide) (by decide) (by decide)]
  have eb (x : Nat) : read x qB = score x 1 6 7 := by
    change corr24 x 0 1 6 7 = _
    rw [printed_eq x 0 1 6 7 (by decide) (by decide) (by decide) (by decide),
        score_eq x 1 6 7 (by decide) (by decide) (by decide)]
  constructor
  · simp [legal,qA,qB]
  · intro p hp
    have h := List.all_eq_true.mp upperTest p hp
    simp [both, misses] at h
    rcases h with h|h
    · exact ⟨qA, by simp, by rw [ea,ea]; exact h⟩
    · exact ⟨qB, by simp, by rw [eb,eb]; exact h⟩

theorem lowTest : check 24 = true := by decide +kernel
#print axioms lowTest

theorem normalized_miss (a b c : Nat)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < 24) :
    ∃ p ∈ candidates, score p.1 a b c = score p.2 a b c := by
  have h₁ := List.all_eq_true.mp lowTest c (List.mem_range.mpr hd)
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr hc)
  have h := List.all_eq_true.mp h₂ a (List.mem_range.mpr hb)
  simp only [lower,misses,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with hz | ((h|h)|h)
  · omega
  · exact ⟨p2,base_subset.1,h⟩
  · exact ⟨p3,base_subset.2.1,h⟩
  · exact ⟨p6,base_subset.2.2,h⟩

theorem single_miss (q : Probe) (hq : legal q) :
    ∃ p ∈ candidates, read p.1 q = read p.2 q := by
  rcases q with ⟨u,v,w,z⟩
  change u < v ∧ v < w ∧ w < z ∧ z < 24 at hq
  obtain ⟨p,hp,he⟩ := normalized_miss (v-u) (w-u) (z-u) (by omega) (by omega) (by omega) (by omega)
  have eq (x : Nat) : read x (u,v,w,z) = score x (v-u) (w-u) (z-u) := by
    change corr24 x u v w z = _
    rw [printed_eq x u v w z (by omega) (by omega) (by omega) (by omega),
        translate x u v w z (by omega) (by omega) (by omega) (by omega),
        score_eq x (v-u) (w-u) (z-u) (by omega) (by omega) (by omega)]
  exact ⟨p,hp,by rw [eq,eq,he]⟩

theorem optimal : solves [qA,qB] ∧ ∀ qs, solves qs → 2 ≤ qs.length := by
  refine ⟨upper,?_⟩
  intro qs h
  cases qs with
  | nil =>
    obtain ⟨q,hq,_⟩ := h.2 p2 base_subset.1
    simp at hq
  | cons q tail =>
    cases tail with
    | nil =>
      obtain ⟨p,hp,he⟩ := single_miss q (h.1 q (by simp))
      obtain ⟨s,hs,hn⟩ := h.2 p hp
      simp only [List.mem_singleton] at hs
      subst s
      exact False.elim (hn he)
    | cons s tail => simp

def tripleCheck (p : Nat × Nat) :=
  (List.range 24).all fun b => (List.range (b+1)).all fun a => misses p a b b

theorem tripleTest : candidates.all tripleCheck = true := by decide +kernel
#print axioms tripleTest

-- 遅延の重複も許した三次相関。二値なので最終点を重ねた四次相関に等しい。
theorem triples
    (p : Nat × Nat) (hp : p ∈ candidates) (u v w : Nat) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < 24) :
    corr24 p.1 u v w w = corr24 p.2 u v w w := by
  have h := List.all_eq_true.mp tripleTest p hp
  have h' := List.all_eq_true.mp h (w-u) (List.mem_range.mpr (by omega))
  have h'' := List.all_eq_true.mp h' (v-u) (List.mem_range.mpr (by omega))
  have eq (x : Nat) : corr24 x u v w w = score x (v-u) (w-u) (w-u) := by
    rw [printed_eq x u v w w (by omega) (by omega) hw hw,
        translate x u v w w (by omega) (by omega) (by omega) (by omega),
        score_eq x (v-u) (w-u) (w-u) (by omega) (by omega) (by omega)]
  rw [eq,eq]
  exact beq_iff_eq.mp h''

#print axioms optimal
#print axioms triples
#print axioms reflected
#print axioms rotations
#print axioms not_dihedral
end Simon

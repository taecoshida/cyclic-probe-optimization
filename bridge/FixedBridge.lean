import RawCover
import Dilation
namespace PER.Generic
set_option maxHeartbeats 1500000
theorem layer_fixed_eq (x b j l m n : Nat) :
    layer (Simon.printed x) 24 b j [l,m,n] = (Simon.Stretch.layer x b j l m n : Int) := by
  unfold layer Simon.Stretch.layer
  congr 1
  apply List.countP_congr
  intro t _
  simp [sample,Simon.Stretch.sample,Bool.and_assoc]

theorem sum_fixed_eq (x y b l m n k : Nat) :
    sumTo (fun j => layer (Simon.printed x) 24 b j [l,m,n] -
        layer (Simon.printed y) 24 b j [l,m,n]) k =
     (Simon.Stretch.sumTo (fun j => Simon.Stretch.layer x b j l m n) k : Int) -
     (Simon.Stretch.sumTo (fun j => Simon.Stretch.layer y b j l m n) k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumTo, Simon.Stretch.sumTo, Simon.Stretch.sumTo, ih,
      layer_fixed_eq,layer_fixed_eq,Int.natCast_add,Int.natCast_add]
    omega

theorem physical_fixed_eq (x y b l m n : Nat) :
    physical (Simon.printed x, Simon.printed y) 24 b [l,m,n] =
      (Simon.Stretch.measure x b l m n : Int) - (Simon.Stretch.measure y b l m n : Int) := by
  exact sum_fixed_eq x y b l m n b

theorem raw_difference4 (x y b a l m n : Nat) (hb : 0<b)
    (ha : a<24*b) (hl : l<24*b) (hm : m<24*b) (hn : n<24*b) :
    rawDifference (Simon.printed x, Simon.printed y) 24 b [a,l,m,n] =
    (Simon.Stretch.measure x b (shiftIndex (24*b) l a) (shiftIndex (24*b) m a) (shiftIndex (24*b) n a) : Int) -
    Simon.Stretch.measure y b (shiftIndex (24*b) l a) (shiftIndex (24*b) m a) (shiftIndex (24*b) n a) := by
  let p : Pair := (Simon.printed x, Simon.printed y)
  have hpos : 0<24*b := by omega
  have hls : ∀ q∈[l,m,n],q<24*b := by simp [hl,hm,hn]
  change rawDifference p 24 b [a,l,m,n] = _
  unfold rawDifference
  rw [raw_eq_anchored p.1 24 b a [l,m,n] hpos ha hls,
    raw_eq_anchored p.2 24 b a [l,m,n] hpos ha hls]
  change cyclicDifference p 24 b (normalized (24*b) a [l,m,n]) = _
  rw [← physical_eq_cyclic]
  exact physical_fixed_eq x y b _ _ _

#print axioms physical_fixed_eq
#print axioms raw_difference4
end PER.Generic

import Phase
import FastScore
import Probe99Data
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Oriented.Stretch
open Simon Simon.Stretch

def fast2 (x l m n : Nat) := fastScore x ((l/2+l%2)%24) ((m/2+m%2)%24) ((n/2+n%2)%24) +
  fastScore x (l/2) (m/2) (n/2)

theorem fast2_correct (x l m n : Nat) (hl : l<48) (hm : m<48) (hn : n<48) :
    fast2 x l m n = measure x 2 l m n := by
  have E (v : Nat) : v/2*2+v%2=v := by omega
  have L (j : Nat) (hj : j<2) := layer_phase x 2 j (l/2) (m/2) (n/2) (l%2) (m%2) (n%2)
      (by omega) (by omega) (by omega) hj (by omega) (by omega) (by omega)
  rw [E,E,E] at L
  have R0 (v : Nat) : phaseIndex (v/2) (v%2) 0 = (v/2+v%2)%24 := by
    unfold phaseIndex
    split <;> omega
  have R1 (v : Nat) (hv : v<48) : phaseIndex (v/2) (v%2) 1 = v/2 := by
    unfold phaseIndex
    rw [ite_eq_right (by omega)]
    omega
  have L0 := L 0 (by decide)
  have L1 := L 1 (by decide)
  rw [R0,R0,R0] at L0
  rw [R1 l hl,R1 m hm,R1 n hn] at L1
  unfold fast2 Simon.Stretch.measure
  rw [fastScore_correct,fastScore_correct]
  change _ = 0+layer x 2 0 l m n + layer x 2 1 l m n
  rw [L0,L1,Nat.zero_add]

def ask2 (p : Nat × Nat) (l m n : Nat) : Bool := fast2 p.1 l m n != fast2 p.2 l m n

def projection2 (l m n : Nat) : Nat :=
  (ask2 r2 l m n).toNat ||| ((ask2 r88 l m n).toNat <<< 1) |||
  ((ask2 r66 l m n).toNat <<< 2) ||| ((ask2 r91 l m n).toNat <<< 3) |||
  ((ask2 r94 l m n).toNat <<< 4) ||| ((ask2 r22 l m n).toNat <<< 5) |||
  ((ask2 r32 l m n).toNat <<< 6) ||| ((ask2 r47 l m n).toNat <<< 7)

def maximal2 : List Nat := [46,89,102,149,170,197,202,210,233,252]

def projAllowed2 (v : Nat) := maximal2.any fun m => (v &&& m) == v

def slice2 (n : Nat) := (List.range n).all fun m => (List.range m).all fun l =>
  l == 0 || projAllowed2 (projection2 l m n)
#print axioms fast2_correct
end Oriented.Stretch


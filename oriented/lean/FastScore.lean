import SimonProbe
set_option maxHeartbeats 0
namespace Simon

theorem count_shift (m k n : Nat) : count m (k+n) = count m k + count (m >>> k) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [show k+(n+1)=(k+n)+1 by omega,count,count,ih,Nat.testBit_shiftRight,Nat.add_assoc]

theorem count_low (m k n : Nat) (hn : n≤k) : count (m%2^k) n = count m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih (by omega),Nat.testBit_mod_two_pow]
    simp [show n<k by omega]

def lookup4 (m : Nat) := (0x4332322132212110 >>> (4*(m%16))) % 16

theorem lookup4_table : ∀ m : Fin 16, lookup4 m.val = count m.val 4 := by decide +kernel

theorem lookup4_correct (m : Nat) : lookup4 m = count m 4 := by
  have h := lookup4_table ⟨m%16, Nat.mod_lt _ (by decide)⟩
  change lookup4 (m%16) = count (m%16) 4 at h
  have H := count_low m 4 4 (by decide)
  change count (m%16) 4 = count m 4 at H
  rw [← H,← h]
  simp [lookup4]

def fastCount (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lookup4 m + fastCount (m >>> 4) n

theorem fastCount_correct (m n : Nat) : fastCount m n = count m (4*n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [fastCount,lookup4_correct,ih,show 4*(n+1)=4+4*n by omega,count_shift]

def fastScore (x a c d : Nat) := fastCount (mask x a c d) 6

theorem fastScore_correct (x a c d : Nat) : fastScore x a c d = score x a c d := by
  unfold fastScore score
  exact fastCount_correct _ _
#print axioms fastScore_correct
end Simon


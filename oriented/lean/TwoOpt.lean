import TwoCert0
import TwoCert1
import TwoCert2
import TwoCert3
import TwoDraft
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Oriented.Stretch

theorem allSlices2 (n : Nat) (hn : n<48) : slice2 n = true := by
  have H : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sliceCert0
  · exact sliceCert1
  · exact sliceCert2
  · exact sliceCert3
  · exact sliceCert4
  · exact sliceCert5
  · exact sliceCert6
  · exact sliceCert7
  · exact sliceCert8
  · exact sliceCert9
  · exact sliceCert10
  · exact sliceCert11
  · exact sliceCert12
  · exact sliceCert13
  · exact sliceCert14
  · exact sliceCert15
  · exact sliceCert16
  · exact sliceCert17
  · exact sliceCert18
  · exact sliceCert19
  · exact sliceCert20
  · exact sliceCert21
  · exact sliceCert22
  · exact sliceCert23
  · exact sliceCert24
  · exact sliceCert25
  · exact sliceCert26
  · exact sliceCert27
  · exact sliceCert28
  · exact sliceCert29
  · exact sliceCert30
  · exact sliceCert31
  · exact sliceCert32
  · exact sliceCert33
  · exact sliceCert34
  · exact sliceCert35
  · exact sliceCert36
  · exact sliceCert37
  · exact sliceCert38
  · exact sliceCert39
  · exact sliceCert40
  · exact sliceCert41
  · exact sliceCert42
  · exact sliceCert43
  · exact sliceCert44
  · exact sliceCert45
  · exact sliceCert46
  · exact sliceCert47

theorem optimal2Final : solvesN 2 three2 ∧ three2.length=3 ∧ ∀ qs, solvesN 2 qs → 3≤qs.length := optimal2 allSlices2

#print axioms allSlices2
#print axioms optimal2Final
end Oriented.Stretch

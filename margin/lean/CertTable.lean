import CertDefs
namespace Simon.Stretch.Margin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem cert0 : checkCert 0=true := by decide +kernel
theorem cert1 : checkCert 1=true := by decide +kernel
theorem cert2 : checkCert 2=true := by decide +kernel
theorem cert3 : checkCert 3=true := by decide +kernel
theorem cert4 : checkCert 4=true := by decide +kernel
theorem cert5 : checkCert 5=true := by decide +kernel
theorem cert6 : checkCert 6=true := by decide +kernel
theorem cert7 : checkCert 7=true := by decide +kernel
theorem cert8 : checkCert 8=true := by decide +kernel
theorem cert9 : checkCert 9=true := by decide +kernel
theorem cert10 : checkCert 10=true := by decide +kernel
theorem cert11 : checkCert 11=true := by decide +kernel
theorem cert12 : checkCert 12=true := by decide +kernel
theorem cert13 : checkCert 13=true := by decide +kernel
theorem cert14 : checkCert 14=true := by decide +kernel
theorem cert15 : checkCert 15=true := by decide +kernel
theorem cert16 : checkCert 16=true := by decide +kernel
theorem cert17 : checkCert 17=true := by decide +kernel
theorem cert18 : checkCert 18=true := by decide +kernel
theorem cert19 : checkCert 19=true := by decide +kernel
theorem cert20 : checkCert 20=true := by decide +kernel
theorem cert21 : checkCert 21=true := by decide +kernel
theorem cert22 : checkCert 22=true := by decide +kernel
theorem cert23 : checkCert 23=true := by decide +kernel
theorem certAll (a:Nat) (ha:a<24) : checkCert a=true := by
  have h : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact cert0
  · rw [h]; exact cert1
  · rw [h]; exact cert2
  · rw [h]; exact cert3
  · rw [h]; exact cert4
  · rw [h]; exact cert5
  · rw [h]; exact cert6
  · rw [h]; exact cert7
  · rw [h]; exact cert8
  · rw [h]; exact cert9
  · rw [h]; exact cert10
  · rw [h]; exact cert11
  · rw [h]; exact cert12
  · rw [h]; exact cert13
  · rw [h]; exact cert14
  · rw [h]; exact cert15
  · rw [h]; exact cert16
  · rw [h]; exact cert17
  · rw [h]; exact cert18
  · rw [h]; exact cert19
  · rw [h]; exact cert20
  · rw [h]; exact cert21
  · rw [h]; exact cert22
  · rw [h]; exact cert23

theorem certificate (a c d:Nat) (ha:a<24) (hc:c<24) (hd:d<24) : certProp a c d := by
  have h1 := List.all_eq_true.mp (certAll a ha) c (List.mem_range.mpr hc)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  exact of_decide_eq_true h2


#print axioms certificate
end Simon.Stretch.Margin

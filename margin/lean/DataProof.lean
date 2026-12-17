import DataDefs
namespace Simon.Stretch.Margin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem data0 : checkBlock 0=true := by decide +kernel
theorem data1 : checkBlock 1=true := by decide +kernel
theorem data2 : checkBlock 2=true := by decide +kernel
theorem data3 : checkBlock 3=true := by decide +kernel
theorem data4 : checkBlock 4=true := by decide +kernel
theorem data5 : checkBlock 5=true := by decide +kernel
theorem data6 : checkBlock 6=true := by decide +kernel
theorem data7 : checkBlock 7=true := by decide +kernel
theorem data8 : checkBlock 8=true := by decide +kernel
theorem data9 : checkBlock 9=true := by decide +kernel
theorem data10 : checkBlock 10=true := by decide +kernel
theorem data11 : checkBlock 11=true := by decide +kernel
theorem data12 : checkBlock 12=true := by decide +kernel
theorem data13 : checkBlock 13=true := by decide +kernel
theorem data14 : checkBlock 14=true := by decide +kernel
theorem data15 : checkBlock 15=true := by decide +kernel
theorem data16 : checkBlock 16=true := by decide +kernel
theorem data17 : checkBlock 17=true := by decide +kernel
theorem data18 : checkBlock 18=true := by decide +kernel
theorem data19 : checkBlock 19=true := by decide +kernel
theorem data20 : checkBlock 20=true := by decide +kernel
theorem data21 : checkBlock 21=true := by decide +kernel
theorem data22 : checkBlock 22=true := by decide +kernel
theorem data23 : checkBlock 23=true := by decide +kernel
theorem dataOK (r:Nat) (hr:r<24) : checkBlock r=true := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact data0
  · rw [h]; exact data1
  · rw [h]; exact data2
  · rw [h]; exact data3
  · rw [h]; exact data4
  · rw [h]; exact data5
  · rw [h]; exact data6
  · rw [h]; exact data7
  · rw [h]; exact data8
  · rw [h]; exact data9
  · rw [h]; exact data10
  · rw [h]; exact data11
  · rw [h]; exact data12
  · rw [h]; exact data13
  · rw [h]; exact data14
  · rw [h]; exact data15
  · rw [h]; exact data16
  · rw [h]; exact data17
  · rw [h]; exact data18
  · rw [h]; exact data19
  · rw [h]; exact data20
  · rw [h]; exact data21
  · rw [h]; exact data22
  · rw [h]; exact data23

theorem rawOK (r a c d:Nat) (hr:r<24) (ha:a≤c) (hc:c≤d) (hd:d<24)
    (hraw:raw r a c d ≠ 0) : entry (raw r a c d)=diff r a c d := by
  have h1 := List.all_eq_true.mp (dataOK r hr) a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 d (List.mem_range.mpr hd)
  simpa [checkCell,ha,hc,hraw] using h3

theorem lookupOK (r a c d:Nat) (hr:r<24) (ha:a<24) (hc:c<24) (hd:d<24)
    (hlookup:lookup r a c d ≠ 0) : entry (lookup r a c d)=diff r a c d := by
  have h:=canonical_decode a c d ha hc hd
  dsimp at h
  rw [lookup,rawOK _ _ _ _ hr h.1 h.2.1 h.2.2 hlookup]
  have h1 := canonical (getPair r).1 a c d ha hc hd
  have h2 := canonical (getPair r).2 a c d ha hc hd
  simp only [sscore] at h1 h2
  simp only [diff]
  rw [h1,h2]

#print axioms dataOK
#print axioms lookupOK
end Simon.Stretch.Margin

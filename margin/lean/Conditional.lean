import DataProof
import CertDefs
import Phase
namespace Simon.Stretch.Margin
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rowV_ok (r a c d:Nat) (ha:a<24) (hc:c<24) (hd:d<24)
    (h:rowReady r a c d) : rowV r a c d = directV r a c d := by
  rcases h with ⟨hr,h0,h1,h2,h3⟩
  have hb (x:Nat) : bump x < 24 := by unfold bump; omega
  unfold rowV directV
  rw [lookupOK _ _ _ _ hr ha hc hd h0,lookupOK _ _ _ _ hr (hb _) hc hd h1,
    lookupOK _ _ _ _ hr (hb _) (hb _) hd h2,lookupOK _ _ _ _ hr (hb _) (hb _) (hb _) h3]

theorem conditionalTemplateBound (certificate : ∀ a c d:Nat, a<24 → c<24 → d<24 → certProp a c d) (w:W) (a c d:Nat) (ha:a<24) (hc:c<24) (hd:d<24) :
    ∃ r, r<24 ∧ absDot w (directV r a c d) ≤ total w/2 := by
  let q:=certCode a c d
  let r0:=rowIx q 0
  let r1:=rowIx q 1
  let r2:=rowIx q 2
  let r3:=rowIx q 3
  let r4:=rowIx q 4
  have h:=certificate a c d ha hc hd
  change (if q%4=0 then rowReady r0 a c d ∧ rowV r0 a c d = ⟨0,0,0,0⟩
  else if q%4=1 then rowReady r0 a c d ∧ rowReady r1 a c d ∧ disjoint (rowV r0 a c d) (rowV r1 a c d)
  else rowReady r0 a c d ∧ rowReady r1 a c d ∧ rowReady r2 a c d ∧ rowReady r3 a c d ∧ rowReady r4 a c d ∧
    signed (rowV r0 a c d) ∧ omissionA (rowV r1 a c d) ∧ omissionC (rowV r2 a c d) ∧
    omissionD (rowV r3 a c d) ∧ omissionE (rowV r4 a c d)) at h
  have finish (r:Nat) (hr:rowReady r a c d)
      (h:absDot w (rowV r a c d) ≤ total w/2) :
      ∃ i, i<24 ∧ absDot w (directV i a c d) ≤ total w/2 := by
    exact ⟨r,hr.1,rowV_ok _ _ _ _ ha hc hd hr ▸ h⟩
  split at h
  · exact finish r0 h.1 (zeroBound _ _ h.2)
  · split at h
    · rcases h with ⟨hr0,hr1,hh⟩
      rcases pairBound w _ _ hh with h0|h1
      · exact finish r0 hr0 h0
      · exact finish r1 hr1 h1
    · rcases h with ⟨hr0,hr1,hr2,hr3,hr4,H,A,C,D,E⟩
      by_cases wa : total w/2 < w.a
      · exact finish r1 hr1 (omitA _ _ A wa)
      by_cases wc : total w/2 < w.c
      · exact finish r2 hr2 (omitC _ _ C wc)
      by_cases wd : total w/2 < w.d
      · exact finish r3 hr3 (omitD _ _ D wd)
      by_cases we : total w/2 < w.e
      · exact finish r4 hr4 (omitE _ _ E we)
      exact finish r0 hr0 (signedBound _ _ H (by omega) (by omega) (by omega) (by omega))

theorem conditionalUpperMargin (certificate : ∀ a c d:Nat, a<24 → c<24 → d<24 → certProp a c d) (b l m n:Nat) (hb:0<b) (hl:l<24*b) (hm:m<24*b) (hn:n<24*b) :
    ∃ p ∈ candidates, ((measure p.1 b l m n:Int)-measure p.2 b l m n).natAbs ≤ b/2 := by
  obtain ⟨a,c,d,e,f,g,ha,hc,hd,he,hf,hg,Q⟩ := existsSorted b l m n hb hl hm hn
  let w : W := ⟨b-e,e-f,f-g,g⟩
  have hw : total w=b := by dsimp [total,w]; omega
  obtain ⟨r,hr,hR⟩ := conditionalTemplateBound certificate w a c d ha hc hd
  have hmem := getPair_mem r hr
  refine ⟨getPair r,hmem,?_⟩
  have hdot : ((measure (getPair r).1 b l m n:Int)-measure (getPair r).2 b l m n) = dot w (directV r a c d) := by
    rw [Q _, Q _, phase_formula _ _ _ _ _ _ _ _ ha hc hd he hf hg,phase_formula _ _ _ _ _ _ _ _ ha hc hd he hf hg]
    simp only [w,dot,directV,diff,bump,Int.natCast_add,Int.natCast_mul,Int.mul_sub]
    omega
  rw [hdot]
  simpa only [absDot,hw] using hR

theorem lowerMargin (b:Nat) (hb:2≤b) :
    ∀ p ∈ candidates, b/2 ≤ ((probe p.1 b (b/2):Int)-probe p.2 b (b/2)).natAbs := by
  intro p hp
  have h:=(one_probe b hb).2.2.2.2 p hp
  omega

/-- Every anchored four-point probe has a gap at most floor(b/2) on at
least one of the 24 orientation-expanded nonmirror Simon pairs, and
the explicit probe attains that worst-pair gap for every b>=2. -/
theorem conditionalOptimalMargin (certificate : ∀ a c d:Nat, a<24 → c<24 → d<24 → certProp a c d) (b:Nat) (hb:2≤b) :
    (∀ l m n, l<24*b → m<24*b → n<24*b →
      ∃ p ∈ candidates, ((measure p.1 b l m n:Int)-measure p.2 b l m n).natAbs ≤ b/2) ∧
    (∀ p ∈ candidates, b/2 ≤ ((probe p.1 b (b/2):Int)-probe p.2 b (b/2)).natAbs) := by
  exact ⟨fun l m n hl hm hn => conditionalUpperMargin certificate b l m n (by omega) hl hm hn,lowerMargin b hb⟩


#print axioms conditionalTemplateBound
#print axioms conditionalUpperMargin
#print axioms conditionalOptimalMargin
end Simon.Stretch.Margin

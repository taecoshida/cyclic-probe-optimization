import TwoDraft
import Phase
import OrientedStretch
set_option maxHeartbeats 0
namespace Oriented.Stretch
open Simon Simon.Stretch

def missPhases (p : Nat × Nat) (a c d : Nat) : Prop :=
  score p.1 a c d = score p.2 a c d ∧
  score p.1 ((a+1)%24) c d = score p.2 ((a+1)%24) c d ∧
  score p.1 ((a+1)%24) ((c+1)%24) d = score p.2 ((a+1)%24) ((c+1)%24) d ∧
  score p.1 ((a+1)%24) ((c+1)%24) ((d+1)%24) = score p.2 ((a+1)%24) ((c+1)%24) ((d+1)%24)

def TemplateOK := ∀ a c d : Nat, a<24 → c<24 → d<24 → ∃ p ∈ pairs, missPhases p a c d

theorem noOne (cert : TemplateOK) (b : Nat) (hb : 0<b) (q : ProbeN) (hq : legalN b q) :
    ∃ p ∈ pairs, readN p.1 b q = readN p.2 b q := by
  rcases q with ⟨l,m,n⟩
  change 0<l ∧ l<m ∧ m<n ∧ n<24*b at hq
  obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := existsSorted b l m n hb (by omega) (by omega) hq.2.2.2
  obtain ⟨p,hp,H⟩ := cert a c d A C D
  refine ⟨p,hp,?_⟩
  unfold readN
  change Simon.Stretch.measure p.1 b l m n = Simon.Stretch.measure p.2 b l m n
  rw [Q p.1,Q p.2,phase_formula _ _ _ _ _ _ _ _ A C D E F G,phase_formula _ _ _ _ _ _ _ _ A C D E F G]
  rcases H with ⟨H0,H1,H2,H3⟩
  rw [H0,H1,H2,H3]

theorem lowerAll (cert : TemplateOK) (b : Nat) (hb : 0<b) (qs : List ProbeN) (hs : solvesN b qs) : 2≤qs.length := by
  by_cases H : 2≤qs.length
  · exact H
  exfalso
  cases qs with
  | nil =>
    obtain ⟨q,hq,_⟩ := hs.2 r0 (by decide)
    simp at hq
  | cons q rest =>
    have hq := hs.1 q (by simp)
    obtain ⟨p,hp,hE⟩ := noOne cert b hb q hq
    obtain ⟨r,hr,hR⟩ := hs.2 p hp
    cases rest with
    | nil =>
      have J : r=q := by simpa using hr
      subst r; exact hR hE
    | cons t rest => simp at H

def twoBig (b : Nat) : List ProbeN := [(b,2*b+b/3,7*b),(2*b,4*b,8*b+b/3)]

theorem twoBig_legal (b : Nat) (hb : 3≤b) (q : ProbeN) (hq : q∈twoBig b) : legalN b q := by
  have J : q=(b,2*b+b/3,7*b) ∨ q=(2*b,4*b,8*b+b/3) := by
    change q ∈ [(b,2*b+b/3,7*b),(2*b,4*b,8*b+b/3)] at hq
    rcases List.mem_cons.mp hq with J|J
    · exact Or.inl J
    · exact Or.inr (List.mem_singleton.mp J)
  rcases J with J|J
  · rw [J]; change 0<b ∧ b<2*b+b/3 ∧ 2*b+b/3<7*b ∧ 7*b<24*b; omega
  · rw [J]; change 0<2*b ∧ 2*b<4*b ∧ 4*b<8*b+b/3 ∧ 8*b+b/3<24*b; omega

theorem upperBig (b : Nat) (hb : 3≤b) : solvesN b (twoBig b) := by
  constructor
  · exact twoBig_legal b hb
  · intro p hp
    have H := two_margin b hb p hp
    rcases H with H|H
    · refine ⟨(b,2*b+b/3,7*b),List.mem_cons_self,?_⟩
      have J : pA p.1 b (b/3) ≠ pA p.2 b (b/3) := by omega
      simpa [readN,pA,Nat.one_mul] using J
    · refine ⟨(2*b,4*b,8*b+b/3),List.mem_cons.mpr (Or.inr List.mem_cons_self),?_⟩
      change pB p.1 b (b/3) ≠ pB p.2 b (b/3)
      omega

theorem optimalBig (cert : TemplateOK) (b : Nat) (hb : 3≤b) :
    solvesN b (twoBig b) ∧ (twoBig b).length=2 ∧ ∀ qs, solvesN b qs → 2≤qs.length :=
  ⟨upperBig b hb,rfl,lowerAll cert b (by omega)⟩

#print axioms noOne
#print axioms lowerAll
#print axioms upperBig
#print axioms optimalBig
end Oriented.Stretch

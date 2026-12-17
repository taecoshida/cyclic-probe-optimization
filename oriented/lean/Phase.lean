import Dilation
/-!
Exact phase decomposition, with the three nonzero lags ordered by
decreasing remainder. Quotients need not be sorted. A remainder tie
gives an empty phase. No enumeration assumption is used here.
-/
namespace Simon.Stretch

theorem sumTo_congr' (u v : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → u i = v i) : sumTo u n = sumTo v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo,sumTo,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem sumTo_cut (u : Nat → Nat) (m n : Nat) :
    sumTo u (m+n) = sumTo u m + sumTo (fun j => u (m+j)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega, sumTo, sumTo, ih, Nat.add_assoc]

theorem sumTo_constant (n c : Nat) : sumTo (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih,Nat.succ_mul]

theorem sumTo_region (u : Nat → Nat) (a z c : Nat)
    (h : ∀ j, a≤j → j<z → u j=c) :
    sumTo (fun j => u (a+j)) (z-a) = (z-a)*c := by
  rw [← sumTo_constant (z-a) c]
  apply sumTo_congr'
  intro j hj
  exact h (a+j) (by omega) (by omega)

theorem sumTo_four (u : Nat → Nat) (b e f g w x y z : Nat)
    (hbe : e≤b) (hef : f≤e) (hfg : g≤f)
    (h0 : ∀ j, j<g → u j=w)
    (h1 : ∀ j, g≤j → j<f → u j=x)
    (h2 : ∀ j, f≤j → j<e → u j=y)
    (h3 : ∀ j, e≤j → j<b → u j=z) :
    sumTo u b = g*w+(f-g)*x+(e-f)*y+(b-e)*z := by
  have H0 : sumTo u g = g*w := by
    rw [← sumTo_constant g w]
    exact sumTo_congr' _ _ _ h0
  have H1 : sumTo u f = g*w+(f-g)*x := by
    conv => lhs; rw [show f=g+(f-g) by omega]
    rw [sumTo_cut,H0,sumTo_region u g f x h1]
  have H2 : sumTo u e = g*w+(f-g)*x+(e-f)*y := by
    conv => lhs; rw [show e=f+(e-f) by omega]
    rw [sumTo_cut,H1,sumTo_region u f e y h2]
  conv => lhs; rw [show b=e+(b-e) by omega]
  rw [sumTo_cut,H2,sumTo_region u e b z h3]

def phaseIndex (q e j : Nat) : Nat := (if j<e then q+1 else q)%24

theorem sample_index (x b t j q e : Nat) (hq : q<24) (hj : j<b) (he : e<b) :
    sample x b t j (q*b+e) = printed x ((t+24-phaseIndex q e j)%24) := by
  rw [offset _ _ _ _ _ _ hj he hq]
  unfold phaseIndex
  apply congrArg (printed x)
  split
  · by_cases H : q=23
    · subst q; simp
    · rw [Nat.mod_eq_of_lt (by omega : q+1<24)]
  · rw [Nat.mod_eq_of_lt hq]

theorem layer_phase (x b j a c d e f g : Nat)
    (ha : a<24) (hc : c<24) (hd : d<24)
    (hj : j<b) (he : e<b) (hf : f<b) (hg : g<b) :
    layer x b j (a*b+e) (c*b+f) (d*b+g) =
      score x (phaseIndex a e j) (phaseIndex c f j) (phaseIndex d g j) := by
  have A : phaseIndex a e j < 24 := Nat.mod_lt _ (by decide)
  have C : phaseIndex c f j < 24 := Nat.mod_lt _ (by decide)
  have D : phaseIndex d g j < 24 := Nat.mod_lt _ (by decide)
  rw [score_eq _ _ _ _ A C D, ← printed_eq _ 0 _ _ _ (by decide) A C D]
  have h (t : Nat) := offset x b t j 0 0 hj (by omega) (by decide)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.not_lt_zero,ite_false] at h
  simp only [layer,corr24,h,sample_index x b _ j a e ha hj he,
    sample_index x b _ j c f hc hj hf,sample_index x b _ j d g hd hj hg]

/-- The coefficients are the literal lengths of the four intervals. -/
theorem phase_formula (x b a c d e f g : Nat)
    (ha : a<24) (hc : c<24) (hd : d<24) (he : e<b) (hef : f≤e) (hfg : g≤f) :
    measure x b (a*b+e) (c*b+f) (d*b+g) =
      g*score x ((a+1)%24) ((c+1)%24) ((d+1)%24) +
      (f-g)*score x ((a+1)%24) ((c+1)%24) d +
      (e-f)*score x ((a+1)%24) c d + (b-e)*score x a c d := by
  unfold measure
  apply sumTo_four _ _ _ _ _ _ _ _ _ (by omega) hef hfg
  · intro j hj
    rw [layer_phase _ _ _ _ _ _ _ _ _ ha hc hd (by omega) he (by omega) (by omega)]
    simp [phaseIndex,show j<e by omega,show j<f by omega,show j<g by omega]
  · intro j H J
    rw [layer_phase _ _ _ _ _ _ _ _ _ ha hc hd (by omega) he (by omega) (by omega)]
    simp [phaseIndex,show j<e by omega,show j<f by omega,show ¬j<g by omega,Nat.mod_eq_of_lt hd]
  · intro j H J
    rw [layer_phase _ _ _ _ _ _ _ _ _ ha hc hd (by omega) he (by omega) (by omega)]
    simp [phaseIndex,show j<e by omega,show ¬j<f by omega,show ¬j<g by omega,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd]
  · intro j H J
    rw [layer_phase _ _ _ _ _ _ _ _ _ ha hc hd (by omega) he (by omega) (by omega)]
    simp [phaseIndex,show ¬j<e by omega,show ¬j<f by omega,show ¬j<g by omega,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd]

theorem measure_swap12 (x b d f g : Nat) : measure x b d f g = measure x b f d g := by
  unfold measure
  apply sumTo_congr'
  intro j _
  unfold layer
  congr 1
  funext t
  simp only [Bool.and_comm,Bool.and_left_comm]

theorem measure_swap23 (x b d f g : Nat) : measure x b d f g = measure x b d g f := by
  unfold measure
  apply sumTo_congr'
  intro j _
  unfold layer
  congr 1
  funext t
  simp only [Bool.and_comm,Bool.and_left_comm]

theorem sorted_aux (b l m n : Nat) (hb : 0<b)
    (hl : l<24*b) (hm : m<24*b) (hn : n<24*b)
    (h12 : m%b≤l%b) (h23 : n%b≤m%b) :
    ∃ a c d e f g, a<24 ∧ c<24 ∧ d<24 ∧ e<b ∧ f≤e ∧ g≤f ∧
      ∀ x, measure x b l m n = measure x b (a*b+e) (c*b+f) (d*b+g) := by
  refine ⟨l/b,m/b,n/b,l%b,m%b,n%b,
    (Nat.div_lt_iff_lt_mul hb).mpr hl,(Nat.div_lt_iff_lt_mul hb).mpr hm,
    (Nat.div_lt_iff_lt_mul hb).mpr hn,Nat.mod_lt _ hb,h12,h23,?_⟩
  intro x
  have E (v : Nat) : v/b*b+v%b = v := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [E,E,E]

/-- Reorder the three non-anchor lags by their remainder, without changing
the anchored measurement for any word. Quotient and residue bounds follow
from the original range of the three lags. -/
theorem existsSorted (b l m n : Nat) (hb : 0<b)
    (hl : l<24*b) (hm : m<24*b) (hn : n<24*b) :
    ∃ a c d e f g, a<24 ∧ c<24 ∧ d<24 ∧ e<b ∧ f≤e ∧ g≤f ∧
      ∀ x, measure x b l m n = measure x b (a*b+e) (c*b+f) (d*b+g) := by
  by_cases H : m%b ≤ l%b
  · by_cases J : n%b ≤ m%b
    · exact sorted_aux b l m n hb hl hm hn H J
    · by_cases K : n%b ≤ l%b
      · obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := sorted_aux b l n m hb hl hn hm K (by omega)
        exact ⟨a,c,d,e,f,g,A,C,D,E,F,G,fun x => (measure_swap23 _ _ _ _ _).trans (Q x)⟩
      · obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := sorted_aux b n l m hb hn hl hm (by omega) H
        exact ⟨a,c,d,e,f,g,A,C,D,E,F,G,fun x => (measure_swap23 _ _ _ _ _).trans
          ((measure_swap12 _ _ _ _ _).trans (Q x))⟩
  · by_cases J : n%b ≤ l%b
    · obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := sorted_aux b m l n hb hm hl hn (by omega) J
      exact ⟨a,c,d,e,f,g,A,C,D,E,F,G,fun x => (measure_swap12 _ _ _ _ _).trans (Q x)⟩
    · by_cases K : n%b ≤ m%b
      · obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := sorted_aux b m n l hb hm hn hl K (by omega)
        exact ⟨a,c,d,e,f,g,A,C,D,E,F,G,fun x => (measure_swap12 _ _ _ _ _).trans
          ((measure_swap23 _ _ _ _ _).trans (Q x))⟩
      · obtain ⟨a,c,d,e,f,g,A,C,D,E,F,G,Q⟩ := sorted_aux b n m l hb hn hm hl (by omega) (by omega)
        exact ⟨a,c,d,e,f,g,A,C,D,E,F,G,fun x => (measure_swap12 _ _ _ _ _).trans
          ((measure_swap23 _ _ _ _ _).trans ((measure_swap12 _ _ _ _ _).trans (Q x)))⟩

#print axioms phase_formula
#print axioms existsSorted
end Simon.Stretch

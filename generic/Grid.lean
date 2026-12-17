import Std

/-! A deterministic multivariate linear hyperplane avoidance certificate.
    Std only.  Finite lists allow repeated candidates.  Every coordinate
    of the chosen grid point belongs to {1,…,P+1}. -/
namespace PER.Generic
set_option maxHeartbeats 1000000

inductive Affine : Nat → Type
  | constant : Int → Affine 0
  | more {k : Nat} : Int → Affine k → Affine (k+1)

def Affine.nz : Affine k → Prop
  | .constant c => c ≠ 0
  | .more a f => a ≠ 0 ∨ f.nz

def Affine.eval : Affine k → List Nat → Int
  | .constant c, _ => c
  | .more a f, x::xs => a * (x : Int) + f.eval xs
  | .more _ f, [] => f.eval []

def Affine.leading : Affine (k+1) → Int
  | .more a _ => a

def Affine.tail : Affine (k+1) → Affine k
  | .more _ f => f

theorem eval_cons (f : Affine (k+1)) (x : Nat) (xs : List Nat) :
    f.eval (x::xs) = f.leading * (x : Int) + f.tail.eval xs := by
  cases f <;> rfl

theorem tail_nz (f : Affine (k+1)) (hn : f.nz) (hz : f.leading = 0) : f.tail.nz := by
  cases f with
  | more a g =>
    simp only [Affine.nz, Affine.leading, Affine.tail] at *
    exact hn.resolve_left (by simpa using hz)

theorem unique_zero (f : Affine (k+1)) (xs : List Nat)
    (hn : f.leading ≠ 0) (x y : Nat)
    (hx : f.eval (x::xs) = 0) (hy : f.eval (y::xs) = 0) : x=y := by
  rw [eval_cons] at hx hy
  have he : f.leading * ((x : Int) - (y : Int)) = 0 := by
    rw [Int.mul_sub]
    omega
  rcases Int.mul_eq_zero.mp he with h|h
  · contradiction
  · omega

noncomputable def badRoot (f : Affine (k+1)) (xs : List Nat) : Nat := by
  classical
  exact if h : ∃ x : Nat, f.eval ((x+1)::xs) = 0 then Classical.choose h else 0

theorem badRoot_eq (f : Affine (k+1)) (xs : List Nat) (x : Nat)
    (hn : f.leading ≠ 0) (hx : f.eval ((x+1)::xs) = 0) :
    badRoot f xs = x := by
  classical
  unfold badRoot
  have he : ∃ z : Nat, f.eval ((z+1)::xs) = 0 := ⟨x,hx⟩
  rw [dite_eq_left he]
  have h := unique_zero f xs hn (Classical.choose he+1) (x+1) (Classical.choose_spec he) hx
  omega

theorem missing_index (P : Nat) (forbid : List Nat) (hlen : forbid.length ≤ P) :
    ∃ x : Nat, x < P+1 ∧ x ∉ forbid := by
  classical
  apply Classical.byContradiction
  intro hn
  have sub : List.range (P+1) ⊆ forbid := by
    intro x hx
    exact Classical.byContradiction (fun hh => hn ⟨x,List.mem_range.mp hx,hh⟩)
  have h := List.Nodup.length_le_of_subset List.nodup_range sub
  rw [List.length_range] at h
  omega

def zeroTails (fs : List (Affine (k+1))) : List (Affine k) :=
    fs.filterMap (fun f => if f.leading = 0 then some f.tail else none)

theorem tails_nz (fs : List (Affine (k+1))) (hfs : ∀ f ∈ fs, f.nz) :
    ∀ f ∈ zeroTails fs, f.nz := by
  intro f hf
  obtain ⟨g,hg,he⟩ := List.mem_filterMap.mp hf
  split at he
  · have e : g.tail = f := Option.some.inj he
    rw [← e]
    exact tail_nz g (hfs g hg) (by assumption)
  · contradiction

theorem zeroTails_mem (fs : List (Affine (k+1))) (f : Affine (k+1))
    (hf : f ∈ fs) (h : f.leading = 0) :
    f.tail ∈ zeroTails fs := by
  apply List.mem_filterMap.mpr
  exact ⟨f,hf,by simp [h]⟩

theorem grid_avoid (k P : Nat) (fs : List (Affine k)) (hlen : fs.length ≤ P)
    (hn : ∀ f ∈ fs, f.nz) :
    ∃ ws : List Nat, ws.length = k ∧
      (∀ x ∈ ws, 1 ≤ x ∧ x ≤ P+1) ∧ (∀ f ∈ fs, f.eval ws ≠ 0) := by
  classical
  induction k with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    intro f hf
    cases f with
    | constant c => exact hn (.constant c) hf
  | succ k ih =>
    have hlt : (zeroTails fs).length ≤ P :=
      Nat.le_trans (List.length_filterMap_le ..) hlen
    obtain ⟨xs,hxlen,hxb,hxe⟩ := ih (zeroTails fs) hlt (tails_nz fs hn)
    let forbidden : List Nat := fs.map (fun f => badRoot f xs)
    obtain ⟨z,hz,hnz⟩ := missing_index P forbidden (by simpa [forbidden] using hlen)
    refine ⟨(z+1)::xs, by simp [hxlen], ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with he|hm
      · subst t; omega
      · exact hxb t hm
    · intro f hf he
      by_cases h0 : f.leading = 0
      · have htail := hxe f.tail (zeroTails_mem fs f hf h0)
        rw [eval_cons,h0,Int.zero_mul,Int.zero_add] at he
        exact htail he
      · have hm : badRoot f xs ∈ forbidden := List.mem_map.mpr ⟨f,hf,rfl⟩
        rw [badRoot_eq f xs z h0 he] at hm
        exact hnz hm

end PER.Generic

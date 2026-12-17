import Grid
namespace PER.Generic
set_option maxHeartbeats 1000000

def nonzeroHead (fs : List (Affine (k+1))) : List (Affine (k+1)) :=
  fs.filter (fun f => f.leading != 0)

theorem partition_lengths (fs : List (Affine (k+1))) :
    (zeroTails fs).length + (nonzeroHead fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f.leading = 0 <;>
      simp [zeroTails, nonzeroHead, h] at * <;> omega

theorem simplex_avoid (k : Nat) (fs : List (Affine k))
    (hn : ∀ f ∈ fs, f.nz) :
    ∃ ws : List Nat, ws.length = k ∧
      (∀ x ∈ ws, 1 ≤ x) ∧ ws.sum ≤ k + fs.length ∧
      (∀ f ∈ fs, f.eval ws ≠ 0) := by
  classical
  induction k with
  | zero =>
    refine ⟨[], rfl, by simp, by simp, ?_⟩
    intro f hf
    cases f with
    | constant c => exact hn (.constant c) hf
  | succ k ih =>
    obtain ⟨xs,hxlen,hxb,hxsum,hxe⟩ := ih (zeroTails fs) (tails_nz fs hn)
    let active := nonzeroHead fs
    let forbidden := active.map (fun f => badRoot f xs)
    obtain ⟨z,hz,hnz⟩ := missing_index active.length forbidden (by simp [forbidden])
    have hlen := partition_lengths fs
    refine ⟨(z+1)::xs, by simp [hxlen], ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with he|hm
      · subst t; omega
      · exact hxb t hm
    · simp only [List.sum_cons]
      have hact : active.length = (nonzeroHead fs).length := rfl
      omega
    · intro f hf he
      by_cases h0 : f.leading = 0
      · have htail := hxe f.tail (zeroTails_mem fs f hf h0)
        rw [eval_cons,h0,Int.zero_mul,Int.zero_add] at he
        exact htail he
      · have ha : f ∈ active := List.mem_filter.mpr ⟨hf,by simp [h0]⟩
        have hm : badRoot f xs ∈ forbidden := List.mem_map.mpr ⟨f,ha,rfl⟩
        rw [badRoot_eq f xs z h0 he] at hm
        exact hnz hm

theorem simplex_positive_budget (k P b : Nat) (fs : List (Affine k))
    (hlen : fs.length ≤ P) (hb : k+P+1 ≤ b)
    (hn : ∀ f ∈ fs, f.nz) :
    ∃ w0 : Nat, ∃ ws : List Nat, ws.length = k ∧
      (∀ x ∈ ws, 1 ≤ x) ∧ 1 ≤ w0 ∧ w0 + ws.sum = b ∧
      (∀ f ∈ fs, f.eval ws ≠ 0) := by
  obtain ⟨ws,hwl,hwp,hws,hwe⟩ := simplex_avoid k fs hn
  exact ⟨b-ws.sum,ws,hwl,hwp,by omega,by omega,hwe⟩

#print axioms simplex_avoid
#print axioms simplex_positive_budget
end PER.Generic

import Inverse.VaultReturnPathStep

/-! # The last counted sibling reaches the source of the upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Fence
variable (f : Fence M d j t s r)
include f

theorem source : par M 1 (d+r) = some (d+s) ∧ entry M 2 (d+r) = 0 := by
  have g := f.window
  have X := (sInvXJ_std g.std.1 g.std.2).1
  obtain ⟨m,he,hp⟩ := upg_target_par0 X.r0p f.jump
  rw [(mem_children_iff.mp f.rise.child).2] at hp
  cases hp
  exact ⟨he,by have := X.z2 (d+r);have := (upg_e12 f.jump).2;omega⟩

theorem last_path (hn : d+r+1 ∉ CL (M.take (d+t)) (d+s)) :
    ∃ A b, CL (M.take (d+t)) (d+s) = A ++ [b] ∧ b ≤ d+r ∧
      ColPath (M.take (d+t)) (true,b) (false,d+r) := by
  have g := f.window
  have := g.before
  have := g.size
  have := f.limits
  have X := (sInvXJ_std g.std.1 g.std.2).1
  have ht := Sibling.take (i:=d+t) g.std
  have Y := (sInvXJ_std ht.1 ht.2).1
  have hm : d+r < (M.take (d+t)).length := by rw [List.length_take];omega
  obtain ⟨k,hk,hend,_,hnext⟩ := jump_sib X.r0p f.rise.child (by simpa using f.jump)
  simp only [Nat.add_sub_cancel] at hend
  have := hend.1
  have hk' : k ∈ children (M.take (d+t)) (d+s) := by
    rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true (by omega)⟩
  have en : EndAt (M.take (d+t)) k (d+r) := by
    refine ⟨hend.1,fun i h h' => ?_,?_⟩
    · exact (anc0_congr_le (B:=d+r) (fun _ h => par_take M 0 _ (by omega : _ < d+t)) h').mpr
        (hend.2.1 _ h h')
    intro anc
    by_cases h : d+r+1 < d+t
    · exact hend.2.2 ((anc0_congr_le (B:=d+r+1) (fun _ h => par_take M 0 _ (by omega : _ < d+t))
        le_rfl).mp anc)
    have le := anc0_e0_lt anc (by omega)
    rw [entry_out' (k:=d+r+1) (by rw [List.length_take];omega) 0] at le
    omega
  have hz : entry (M.take (d+t)) 2 (d+r) = 0 := by
    rw [entry_take M 2 (by omega),f.source.2]
  have path : ColPath (M.take (d+t)) (true,k) (false,d+r) := by
    rcases colReach_of_endAt Y en hm with path|⟨_,_,_,he,_⟩
    · exact path
    have := e2_of_col he
    omega
  have max (b) (hb : b ∈ CL (M.take (d+t)) (d+s)) : b ≤ k := by
    have ch := cl_mem_children hb
    have := (mem_children ch).2
    rw [List.length_take] at this
    rw [children_take,List.mem_filter] at ch
    by_contra! h
    have le := hnext b ch.1 h
    have ne : d+r+1 ≠ b := by intro e;subst b;contradiction
    exact not_anc_sib f.rise.child ch.1 ne
      (anc_between f.rise.path _ le (by omega))
  have end_at (b) (hb : b ∈ CL (M.take (d+t)) (d+s))
      (le : ∀ e ∈ CL (M.take (d+t)) (d+s), e ≤ b)
      (hp : ColPath (M.take (d+t)) (true,b) (false,d+r)) :
      ∃ A b, CL (M.take (d+t)) (d+s) = A ++ [b] ∧ b ≤ d+r ∧
        ColPath (M.take (d+t)) (true,b) (false,d+r) := by
    obtain ⟨A,hA⟩ := c1_last_list (cl_sorted _ _) hb le
    exact ⟨A,b,hA,(max b hb).trans hend.1,hp⟩
  by_cases cnt : Counted (M.take (d+t)) (d+s) k
  · exact end_at k (List.mem_filter.mpr ⟨hk',decide_eq_true cnt⟩) max path
  have ne : col (M.take (d+t)) k ≠ Ytosk.bump (M.take (d+t)) (d+s) := by
    rw [col_take M (by omega),bump_take M (by omega)]
    exact fun h => no_jump_after_bump X.r0p X.z2 X.toSInv.bumpE2 hk h f.rise.child
      (by simpa using f.jump) (by simpa using hend.2.1 _ hend.1 le_rfl)
  obtain ⟨hu,htop⟩ := (not_counted_iff cnt).resolve_left ne
  obtain ⟨b,hb,_,last,hp⟩ := previous Y hk' (upg_prev_of_topped Y.toSInv.uat hu htop).2
  refine end_at b hb ?_ (hp.trans (skip (empty Y.toSInv (mem_children hk').2 htop) path))
  intro e he
  apply last _ he
  exact lt_of_le_of_ne (max e he) (by
    intro eq;subst e;exact cnt (of_decide_eq_true (List.mem_filter.mp he).2))

end Fence

#print axioms Fence.last_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

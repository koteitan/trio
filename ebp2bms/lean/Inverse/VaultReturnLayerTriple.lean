import Inverse.VaultReturnInnerNoNew

/-! # Transport of three-column bumps and the upgrade forced by a large index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem Layer.triple (hs : standard M) (v : Layer M x i u)
    (h : m+2 < u)
    (ch : i+m ∈ children M i) (hi : entry M 1 i < entry M 1 (i+m))
    (f : Triple M (i+m)) : Triple M (x+m) := by
  have := v.before
  have := v.size
  have X := (sInvXJ_std hs.1 hs.2).1
  have hb := X.r0p _ _ (mem_children_iff.mp f.bumpChild).2
  have hg := X.r0p _ _ (mem_children_iff.mp f.grand).2
  have hp := par1_of_child (mem_children_iff.mp ch).2 hi
  have mid (s) (sm : s < u) (le : s ≤ m+2) (par : par M 1 (i+s) = some i) :
      entry M 1 (i+s) + entry M 1 x = entry M 1 (x+s) + entry M 1 i := by
    have := f.size
    have lt : i+s < M.length := by omega
    have gd := (v.guard sm (Nat.zero_le s)).mpr (le1_par1_up (le1_self (by omega)) par lt)
    exact v.along 0 s sm gd
  have e := mid m (by omega) (by omega) hp
  have e' := mid (m+1) (by omega) (by omega) (t_bump_par1 f.bumpChild f.shape hp)
  have e'' := mid (m+2) h le_rfl (f.parent ch hi)
  have d := v.depth _ (by omega : m < u)
  have d' := v.depth _ (by omega : m+1 < u)
  have d'' := v.depth _ h
  have bot := v.bot (m+1) (by omega)
  change entry M 2 (i+m+1) = entry M 2 (x+m+1) at bot
  have := e2_of_col f.shape
  have := bump_e1 f.shape
  have := f.mid
  simp only [← Nat.add_assoc] at d' d'' e' e''
  constructor
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  · rw [col_eq_entries,bump];congr 1
    · omega
    exact Prod.ext (by simp only;omega) (by simp only;omega)
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by change entry M 0 (x+m+1) < entry M 0 (x+m+2);omega)⟩
  · omega



theorem high_jump {U : T} (hs : standard M) (hg : Good3 M (valuation M))
    (hi : entry M 2 i = 0) (h : par M 1 c = some i) (bot : entry M 2 c = 0)
    (ch : c+1 ∈ children M i)
    (le : (valuation M).v i < U) (gt : U < (valuation M).v c) :
    upg M c = some (c+1) ∧ entry M 1 i < entry M 1 (c+1) ∧ entry M 2 (c+1) = 1 := by
  have := (mem_children ch).2
  have := par1_entry_lt h
  have vc := hg.ot_v i (by have := par_lt _ _ _ _ h;omega)
  cases e : upg M c with
  | none =>
    rw [(consistent hs.1 hs.2 c (by omega)).2,vRhs,if_neg (by omega),if_pos bot,h,e] at gt
    change U < sf (add ((valuation M).v i) one) at gt
    rw [sf_ot (isOT_add vc isOT_one),add_one_eq_succ vc] at gt
    exact ((succ_le_of_lt le).not_gt gt).elim
  | some k =>
    obtain ⟨j,hp,hq,col',_⟩ := upg_spec e
    rw [h] at hp
    obtain rfl := Option.some.inj hp
    obtain rfl : k = c+1 := by
      by_contra ne
      have := upg_climb_e0 e ne
      have := e0_of_col col'
      have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp ch).2
      omega
    exact ⟨rfl,par1_entry_lt hq,(e2_of_col col').trans (by rw [hi])⟩

theorem high_jump_take {U : T} (hs : standard M) (hv : Prior M) (size : b < M.length)
    (hi : entry M 2 i = 0) (h : par M 1 c = some i) (bot : entry M 2 c = 0)
    (ch : c+1 ∈ children M i) (len : c+1 < b)
    (le : (valuation (M.take b)).v i < U) (gt : U < (valuation (M.take b)).v c) :
    upg M c = some (c+1) ∧ entry M 1 i < entry M 1 (c+1) ∧ entry M 2 (c+1) = 1 := by
  have := par_lt _ _ _ _ h
  have result := high_jump (Sibling.take hs) (hv _ size).1.1
    (by rw [entry_take M 2 (by omega),hi] : entry (M.take b) 2 i = 0)
    (by rw [par_take M 1 _ (by omega),h] : par _ 1 c = some i)
    (by rw [entry_take M 2 (by omega),bot])
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true len⟩) le gt
  rwa [upg_take M len,entry_take M 1 (by omega),entry_take M 1 len,entry_take M 2 len] at result


#print axioms Layer.triple
#print axioms high_jump_take
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

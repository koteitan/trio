import Inverse.VaultReturnTripleValue

/-! # Transport a high bump and its leaf back across a matched row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Triple.take (f : Triple M c) (hl : c+2 < b) : Triple (M.take b) c := by
  constructor
  · rw [children_take,List.mem_filter];exact ⟨f.bumpChild,decide_eq_true (by omega)⟩
  · rw [col_take M (by omega),bump_take M (by omega),f.shape]
  · rw [children_take,List.mem_filter];exact ⟨f.grand,decide_eq_true hl⟩
  · rw [entry_take M 1 hl,entry_take M 1 (by omega),f.mid]

theorem HeartMatch.triple (hs : standard M) (v : HeartMatch M x i r u)
    (hl : x+u ≤ M.length) (h : m+2 < u)
    (ch : i+m ∈ children M i) (hi : entry M 1 i < entry M 1 (i+m))
    (f : Triple M (i+m)) : Triple M (x+m) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hb := X.r0p _ _ (mem_children_iff.mp f.bumpChild).2
  have hg := X.r0p _ _ (mem_children_iff.mp f.grand).2
  have hp := par1_of_child (mem_children_iff.mp ch).2 hi
  have mid (s) (sm : s < u) (le : s ≤ m+2) (par : par M 1 (i+s) = some i) :
      entry M 1 (i+s) = entry M 1 (x+s)+r := by
    have := f.size
    have lt : i+s < M.length := by omega
    have gd := (v.guarded sm (by omega) lt).mpr (le1_par1_up (le1_self (by omega)) par lt)
    rw [v.middle sm,if_pos gd]
  have e := mid m (by omega) (by omega) hp
  have e' := mid (m+1) (by omega) (by omega) (t_bump_par1 f.bumpChild f.shape hp)
  have e'' := mid (m+2) h le_rfl (f.parent ch hi)
  have d := v.depth (by omega : m < u)
  have d' := v.depth (by omega : m+1 < u)
  have d'' := v.depth h
  have bot := e2_of_col (v (m+1) (by omega))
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



theorem branch_level (hs : standard M) (hg : Good3 M (valuation M))
    (hc : c ∈ children M i) (hi : entry M 1 i < entry M 1 c) (ht : entry M 2 c = 1) :
    ∃ W, isOT W = true ∧ (valuation M).v c = add ((valuation M).v i) (omega W) ∧
      omega one ≤ omega W := by
  have cons := consistent hs.1 hs.2
  have vc := (mem_children hc).2
  have ot := hg.ot_v _ ((mem_children hc).1.trans vc)
  have good : Pieces (blocks M (valuation M) c) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons hg (mem_children h).2)
  have hp := par1_of_child (mem_children_iff.mp hc).2 hi
  have eq := subscript cons vc (by omega) (by omega) hp ot good
  have hot := fun e he => (good.terms e he).1
  exact ⟨_,isOT_sumN _ hot,eq,omega_le_omega isOT_one (isOT_sumN _ hot)
    (T2SrcLeaf.mem_le_sumN hot List.mem_cons_self)⟩

#print axioms branch_level
#print axioms HeartMatch.triple
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnTripleFloor

/-! # Only a high branch can exceed the comparison level after shifting -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V D U E F : T}

structure LevelGap (D U F : T) : Prop where
  repr : ∃ W, F = add D (omega W) ∧ F = add U (omega W) ∧ omega one ≤ omega W

theorem level_gap (hs : standard M) (hg : Good3 M (valuation M))
    (hc : c ∈ children M i) (hi : entry M 1 i < entry M 1 c) (ht : entry M 2 c = 1)
    (le : D ≤ U) (abs : Absorbs ((valuation M).v i) D) (abs' : Absorbs ((valuation M).v i) U)
    (lt : U < (valuation M).v c) : LevelGap D U ((valuation M).v c) := by
  obtain ⟨W,ot,e,h⟩ := branch_level hs hg hc hi ht
  rw [e] at lt
  exact ⟨W,e.trans (abs W ot (le.trans_lt lt)).symm,e.trans (abs' W ot lt).symm,h⟩

theorem LevelGap.force (gap : LevelGap D U F) (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (base : (valuation M).v i = D) (u : isOT U = true) (lt : D < U)
    (low : (valuation M).v c < F) (big : F ≤ shf D U ((valuation M).v c)) : Triple M c := by
  subst D
  apply triple_of_high hs
  by_contra h
  have cons := consistent hs.1 hs.2
  have vc := (mem_children hc).2
  have ot := hg.ot_v _ ((mem_children hc).1.trans vc)
  have good : Pieces (blocks M (valuation M) c) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons hg (mem_children h).2)
  have hp := par1_of_child (mem_children_iff.mp hc).2 high
  have eq := subscript cons vc (by omega) (by omega) hp ot good
  obtain ⟨W,l,r,_⟩ := gap.repr
  rw [eq,l] at low
  rw [eq,r,shf_add ot u lt ot good.ot le_rfl,shf_self,
      fixed_weight ot u lt good (low_blocks_of_not_high hs hg path end' hz hc high h)] at big
  exact low.not_ge (add_le_add_left _ (le_of_not_gt (fun h => big.not_gt (add_lt_add_left _ h))))

theorem LevelGap.more (gap : LevelGap D U F) (hs : standard M) (hg : Good3 M (valuation M))
    (f : Triple M c) (hc : c ∈ children M i) (hi : entry M 1 i < entry M 1 c)
    (base : (valuation M).v i = D) (u : isOT U = true) (lt : D < U)
    (big : F ≤ shf D U ((valuation M).v (c+2))) : c+3 < M.length := by
  subst D
  have h := f.size
  by_contra! le
  have he : upg M (c+2) = none := by unfold upg;rw [if_pos (by omega)]
  have ot := hg.ot_v _ ((mem_children hc).1.trans (mem_children hc).2)
  have := f.mid
  have eq : (valuation M).v (c+2) = add ((valuation M).v i) one := by
    rw [(consistent hs.1 hs.2 _ h).2,vRhs,if_neg (by omega),if_pos (f.leaf hs).1,he,f.parent hc hi]
    exact sf_ot (isOT_add ot isOT_one)
  obtain ⟨W,_,r,lo⟩ := gap.repr
  rw [eq,r,shf_add ot u lt ot isOT_one le_rfl,shf_self,sh_one] at big
  exact big.not_gt (add_lt_add_left _ ((show one < omega one by decide).trans_le lo))


#print axioms LevelGap.force
#print axioms LevelGap.more
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

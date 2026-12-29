import Inverse.VaultReturnHighPivot

/-! # A moving index below a later large summand forces another triple -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {D U F : T}

theorem LevelGap.moving (gap : LevelGap D U F) (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (base : (valuation M).v i = D) (u : isOT U = true) (lt : D < U)
    (low : (valuation M).v c ≤ F)
    (move : shf D U ((valuation M).v c) ≠ (valuation M).v c) (big : F ≤ shf D U ((valuation M).v c)) : Triple M c := by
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
  rw [r] at big
  rw [eq,shf_add ot u lt ot good.ot le_rfl,shf_self,
      fixed_weight ot u lt good (low_blocks_of_not_high hs hg path end' hz hc high h)] at big move
  have back : omega W ≤ weight (blocks M (valuation M) c) := le_of_not_gt (fun h => big.not_gt (add_lt_add_left _ h))
  have equal := low.antisymm (add_le_add_left _ back)
  apply move
  exact (add_le_add_left _ (le_of_not_gt (fun h => low.not_gt (add_lt_add_left _ h)))).antisymm big |>.trans
    (r.symm.trans (l.trans equal.symm))


theorem moving_om {V E : T} (v : isOT V = true) (u : isOT U = true)
    (e : isOT E = true) (f : isOT F = true) (lt : V < U) (abs : Absorbs V U)
    (above : V < E) (high : U < add V (Om F)) (pos : z < F)
    (move : shf V U (add V (Om E)) ≠ add V (Om E))
    (big : add V (Om F) ≤ shf V U (add V (Om E))) :
    shf V U E ≠ E ∧ F ≤ shf V U E := by
  have om : omega (Om F) = Om F := omega_psi_zz pos.ne' (isOT_psi_zz f)
  have fix := abs (Om F) (isOT_psi_zz f) (by rwa [om])
  rw [om] at fix
  rw [← fix,shf_add v u lt v (show isOT (Om E) = true from isOT_psi_zz e) le_rfl,shf_self] at big
  rw [shf_add v u lt v (show isOT (Om E) = true from isOT_psi_zz e) le_rfl,shf_self] at move
  unfold Om at big move
  rw [sh_psi_gt above,sh_z] at big move
  have bound := le_of_not_gt (fun h => big.not_gt (add_lt_add_left _ (psi_lt_psi_z_iff.mpr (.inl h))))
  refine ⟨fun he => ?_,bound⟩
  rw [he] at move bound
  have ge : Om F ≤ Om E := by
    rcases bound.eq_or_lt with rfl|gt
    · exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inl gt)).le
  have eq : omega (Om E) = Om E := omega_psi_zz ((z_le _).trans_lt above).ne' (isOT_psi_zz e)
  apply move
  have res := abs (Om E) (isOT_psi_zz e) (by rw [eq];exact high.trans_le (add_le_add_left _ ge))
  rwa [eq] at res


#print axioms LevelGap.moving
#print axioms moving_om
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

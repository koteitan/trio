import Inverse.VaultReturnHighBranch

/-! # Bump grandchildren below a non-topped child have low levels -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem low_blocks_of_not_high (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c)
    (low : ¬ High M c) :
    ∀ row ∈ blocks M (valuation M) c, ∀ e ∈ row, lev e ≤ (valuation M).v i := by
  have cons := consistent hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  simp only [blocks,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]
  intro b hb eq k hk
  have hl := (mem_children hk).2
  rw [o_cl_eq cons hg hl,lev_psi]
  have lt : entry M 1 k < entry M 1 c := by
    by_contra! le
    exact low ⟨b,k,hb,eq,hk,le⟩
  by_cases zero : entry M 1 k = 0
  · rw [(cons _ hl).2,vRhs,if_pos zero];exact z_le _
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (show 0 < entry M 1 k by omega)
  have := (mem_children hc).1
  have := (mem_children hb).1
  have := (mem_children hk).1
  apply le_of_not_gt (t_above0B X J cons hg hr path end' hz (by omega) (by omega)
    zero (grand_zero hs hb eq hk) hp _)
  have := bump_e1 eq
  have := X.r1s _ _ (mem_children_iff.mp hc).2
  have := par1_entry_lt hp
  have a := anc0_of_par M 1 m k hp
  have ab := anc0_par a (par_lt _ _ _ _ hp).ne (mem_children_iff.mp hk).2
  have ac := anc0_par ab (by intro e;subst m;omega) (mem_children_iff.mp hb).2
  have ai := anc0_par ac (by intro e;subst m;omega) (mem_children_iff.mp hc).2
  exact lt_of_le_of_ne ai.le (by intro e;subst m;omega)

theorem low_blocks (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c)
    (open' : topped M c ≠ true) :
    ∀ row ∈ blocks M (valuation M) c, ∀ e ∈ row, lev e ≤ (valuation M).v i := by
  apply low_blocks_of_not_high hs hg path end' hz hc high
  rintro ⟨b,k,hb,eq,hk,le⟩
  have last := ((sInvXJ_std hs.1 hs.2).1.loc.2.2.2 c b k hb eq hk le).2.2.2
  apply open'
  rw [topped,last]
  exact decide_eq_true eq

variable {V U : T} {A : List (List T)}

theorem fixed_weight (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (good : Pieces A) (low : ∀ row ∈ A, ∀ e ∈ row, lev e ≤ V) :
    sh V U (weight A) = weight A := by
  have terms := fun t ht => (good.terms t ht).1
  rw [weight,sh_omega v u lt (isOT_sumN _ terms),sh_sumN v u lt terms,List.map_cons,sh_one,
    List.map_map]
  congr 3
  apply List.map_congr_left
  intro row hr
  have items := fun e he => (good row hr e he).1
  rw [Function.comp_apply,power,sh_omega v u lt (isOT_sumN _ items),sh_sumN v u lt items]
  have same : row.map (sh V U) = row := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    exact fun e he => sh_fix (items e he) (low row hr e he).not_gt
  rw [same]


#print axioms low_blocks
#print axioms fixed_weight
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

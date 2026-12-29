import Inverse.VaultReturnLocalShift

/-! # Shift invariance from the indices read directly from the root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem local_fix (hs : standard M) (hg : Good3 M (valuation M)) (hr : Rk M rk)
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (u : isOT U = true) (lt : (valuation M).v i < U)
    (base : ∀ c, LocalNode M i d c → par M 1 c = some i →
      shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c) :
    ∀ n c, LocalNode M i d c →
      (rk true c ≤ n → sh ((valuation M).v i) U ((valuation M).o c) = (valuation M).o c) ∧
      (rk false c ≤ n → (valuation M).v i < (valuation M).v c →
        shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have cons := consistent hs.1 hs.2
  have v := hg.ot_v _ ((mem_children hd).1.trans (mem_children hd).2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c f
    have hl := f.size
    have rc := hr c hl
    have ci := (mem_children hd).1.trans_le f.inside.le
    constructor
    · intro hn
      by_cases high : (valuation M).v i < (valuation M).v c
      · have fix := (ih _ (rc.1.trans_le hn) c f).2 le_rfl high
        apply fixed_output hs hg hl v u lt high fix
        intro j hj
        have child := cl_mem_children hj
        have cnt : Counted M c j := of_decide_eq_true (List.mem_filter.mp hj).2
        exact (ih _ ((rc.2.1 j child cnt.1 cnt.2).trans_le hn) j
          (f.down high child cnt.1)).1 le_rfl
      apply sh_fix (hg.ot_o c hl)
      rw [o_cl_eq cons hg hl,lev_psi]
      exact high
    intro hn high
    have pos : entry M 1 c ≠ 0 := by
      intro z
      rw [(cons _ hl).2,vRhs,if_pos z] at high
      exact T.not_lt_z _ high
    obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
    rcases lt_trichotomy m i with sm|rfl|gt
    · exact (t_aboveB X J cons hg hr path end' hz c ci (by omega) f.visible pos m hp sm high).elim
    · exact base c f hp
    obtain ⟨node,above⟩ := f.parent hs hd hp gt
    have ot := hg.ot_v _ node.size
    have rank := rc.2.2 pos
    have fix := (ih _ ((rank.1 m hp).trans_le hn) m node).2 le_rfl above
    by_cases bot : entry M 2 c = 0
    · cases jump : upg M c with
      | none =>
        have eq : (valuation M).v c = add ((valuation M).v m) one := by
          rw [(cons _ hl).2,vRhs,if_neg pos,if_pos bot,hp,jump]
          exact sf_ot (isOT_add ot isOT_one)
        rw [eq,shf_add v u lt ot isOT_one above.le,fix,sh_one]
      | some k =>
        have eq := v_upg_eq cons hl pos bot jump (vOpt_ot hg hl)
          (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)
        rw [eq] at high ⊢
        exact (ih _ ((rank.2.1 bot k jump).trans_le hn) k
          (f.target hs hd hp gt jump)).2 le_rfl high
    have good : Pieces (blocks M (valuation M) c) :=
      pieces_iff.mpr (fun _ _ _ _ h => single_o cons hg (mem_children h).2)
    rw [subscript cons hl pos bot hp ot good,shf_add v u lt ot good.ot above.le,fix]
    apply congrArg (add ((valuation M).v m))
    apply fixed_blocks v u lt good
    simp only [blocks,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]
    intro j hj eq k hk
    exact (ih _ ((rank.2.2 bot j hj eq k hk).trans_le hn) k
      (f.under hs hg hr high hp above.le hj eq hk)).1 le_rfl



theorem local_boundary (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (hi : entry M 1 i < entry M 1 d)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation M).v d) = (valuation M).v d)
    (move : sh ((valuation M).v i) U ((valuation M).o d) ≠ (valuation M).o d) :
    ∃ c, LocalNode M i d c ∧ par M 1 c = some i ∧ entry M 2 c = 0 ∧
      shf ((valuation M).v i) U ((valuation M).v c) ≠ (valuation M).v c := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have hp := (mem_children_iff.mp hd).2
  have node : LocalNode M i d d := by
    refine ⟨.refl _,(mem_children hd).2,?_,?_⟩
    · intro p h e
      rw [hp] at h;cases h
      exact hi.ne (bump_e1 e).symm
    intro p h a ne
    exact (h.not_ge (anc0_par a ne hp).le).elim
  by_contra! stable
  apply move
  refine (local_fix hs hg hr path end' hz hd u lt ?_ (rk true d) d node).1 le_rfl
  intro c f par
  by_cases bot : entry M 2 c = 0
  · exact stable c f par bot
  have pc := p1r_child X J ((anc0_of_child hd).trans f.inside)
    ((mem_children hd).1.trans_le f.inside.le) par bot f.clear
  have eq : d = c := by
    by_contra ne
    exact (mem_children hd).1.not_ge (anc0_par f.inside ne pc).le
  rwa [← eq]

#print axioms local_boundary
#print axioms local_fix
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

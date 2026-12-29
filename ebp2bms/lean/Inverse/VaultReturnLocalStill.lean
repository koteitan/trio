import Inverse.VaultReturnStill

/-! # An unchanged evaluation is fixed under the root shift -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {U : T}


theorem local_still (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M)) (hp : p < M.length)
    (hr : Rk (M.take p) rk)
    (path : Anc0 (M.take p) i x) (end' : x+1 = (M.take p).length) (hz : entry (M.take p) 2 i = 0)
    (hd : d ∈ children (M.take p) i) (u : isOT U = true) (lt : (valuation (M.take p)).v i < U)
    (base : ∀ c, LocalNode (M.take p) i d c → par (M.take p) 1 c = some i →
      (valuation (M.take p)).v c = (valuation M).v c →
      shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v c) = (valuation (M.take p)).v c) :
    ∀ n c, LocalNode (M.take p) i d c →
      (rk true c ≤ n → (valuation (M.take p)).o c = (valuation M).o c →
        sh ((valuation (M.take p)).v i) U ((valuation (M.take p)).o c) = (valuation (M.take p)).o c) ∧
      (rk false c ≤ n → (valuation (M.take p)).v i < (valuation (M.take p)).v c →
        (valuation (M.take p)).v c = (valuation M).v c →
        shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v c) = (valuation (M.take p)).v c) := by
  let N := M.take p
  have st := Sibling.take (i:=p) hs
  obtain ⟨X,J⟩ := sInvXJ_std st.1 st.2
  have cons := consistent st.1 st.2
  have good := (hv _ hp).1.1
  have v := good.ot_v _ ((mem_children hd).1.trans (mem_children hd).2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c f
    have hl := f.size
    have rc := hr c hl
    have ci := (mem_children hd).1.trans_le f.inside.le
    constructor
    · intro hn same
      by_cases high : (valuation N).v i < (valuation N).v c
      · have new := consistent hs.1 hs.2
        have eql := congrArg lev same
        have len := hl
        rw [List.length_take] at len
        rw [o_cl_eq cons good hl,o_cl_eq new hg (by omega : c < M.length),lev_psi,lev_psi] at eql
        apply fixed_output st good hl v u lt high ((ih _ (rc.1.trans_le hn) c f).2 le_rfl high eql)
        intro j hj
        have child := cl_mem_children hj
        have cnt : Counted N c j := of_decide_eq_true (List.mem_filter.mp hj).2
        have sub := ih _ ((rc.2.1 j child cnt.1 cnt.2).trans_le hn) j (f.down high child cnt.1)
        exact sub.1 le_rfl (still_child hs hv hg hp hj same)
      apply sh_fix (good.ot_o c hl)
      rw [o_cl_eq cons good hl,lev_psi]
      exact high
    intro hn high same
    have pos : entry (M.take p) 1 c ≠ 0 := by
      intro z
      rw [(cons _ hl).2,vRhs,if_pos z] at high
      exact T.not_lt_z _ high
    obtain ⟨m,hm⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
    rcases lt_trichotomy m i with sm|rfl|gt
    · exact (t_aboveB X J cons good hr path end' hz c ci (by omega) f.visible pos m hm sm high).elim
    · exact base c f hm same
    obtain ⟨node,above⟩ := f.parent st hd hm gt
    have ot := good.ot_v _ node.size
    have rank := rc.2.2 pos
    have cp : c < p := by rw [List.length_take] at hl;omega
    have fixed := read_prefix hs hv cp (par_lt _ _ _ _ hm) hp.le (.inl hm)
    have fix := ((ih _ ((rank.1 m hm).trans_le hn) m node).2 le_rfl above fixed)
    by_cases bot : entry (M.take p) 2 c = 0
    · cases jump : upg (M.take p) c with
      | none =>
        have eq : (valuation (M.take p)).v c = add ((valuation (M.take p)).v m) one := by
          rw [(cons _ hl).2,vRhs,if_neg pos,if_pos bot,hm,jump]
          exact sf_ot (isOT_add ot isOT_one)
        rw [eq,shf_add v u lt ot isOT_one above.le,fix,sh_one]
      | some k =>
        have eq := v_upg_eq cons hl pos bot jump (vOpt_ot good hl)
          (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
        have next := (ih _ ((rank.2.1 bot k jump).trans_le hn) k
          (f.target st hd hm gt jump)).2 le_rfl
        rw [entry_take M 1 cp] at pos
        rw [entry_take M 2 cp] at bot
        have eq' := v_upg_eq (consistent hs.1 hs.2) (cp.trans hp) pos bot (upg_of_take jump).2
          (vOpt_ot hg (cp.trans hp)) (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
        rw [eq] at high
        rw [eq,eq'] at same
        rw [eq]
        exact next high same
    have pieces : Pieces (blocks (M.take p) (valuation (M.take p)) c) :=
      pieces_iff.mpr (fun _ _ _ _ h => single_o cons good (mem_children h).2)
    rw [subscript cons hl pos bot hm ot pieces,shf_add v u lt ot pieces.ot above.le,fix]
    apply congrArg (add _)
    apply fixed_blocks v u lt pieces
    simp only [blocks,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]
    intro j hj eq k hk
    exact (ih _ ((rank.2.2 bot j hj eq k hk).trans_le hn) k
      (f.under st good hr high hm above.le hj eq hk)).1 le_rfl (still_bump hs hv hg hp pos bot hm hj eq hk same)





#print axioms local_still
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

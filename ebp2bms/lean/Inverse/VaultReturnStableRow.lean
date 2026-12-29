import Inverse.VaultReturnSegmentCases

/-! # Bound every summand at a raised bottom-one column in a proper prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem raised_sub_le (hs : standard M) (hg : Good3 M (valuation M))
    (ht : Twins M (valuation M)) (hd : d ∈ children M i)
    (hi : entry M 1 i < entry M 1 d) (hz : entry M 2 d = 1)
    (hc : k ∈ CL M d) : (valuation M).v k ≤ (valuation M).v d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,rank⟩ := rk_std hs.1 hs.2
  have I := X.toSInv
  have ch := cl_mem_children hc
  have hk := (mem_children ch).2
  have dl := (mem_children hd).2
  have h : Ready M (valuation M) rk d :=
    ⟨consistent hs.1 hs.2,rank,dl,fun j hj _ => hg.ot_v j hj,fun j hj _ => hg.ot_o j hj⟩
  have sm := (rank _ hk).1.trans (rank_at_child h hc)
  have le := I.z1c _ _ hz ch
  have zero : entry M 2 k = 0 := of_not_not fun hn => le.not_gt (row_two hs hc hn)
  have par := (mem_children_iff.mp ch).2
  have small := (rank _ dl).1
  by_cases z' : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos z'];exact z_le _
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hp⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero z')
    obtain ⟨ha,hgk,lt,_⟩ := par1_facts hp
    have path := anc0_par ha hgk.ne par
    have hw := (le1_window hk ha).mp (le1_par1_up (le1_self (by omega)) hp hk)
    have gd := (le1_window dl path).mpr
      (fun t hgt htd ne => hw t hgt (htd.trans (anc0_of_child ch)) ne)
    have high := strict_guard h gd (by intro e;subst g;omega) small
    have hot := opt h hk sm
    rw [(h.cons _ hk).2,vRhs,if_neg z',if_pos zero,hu]
    change sf (add (vOpt (valuation M) (Ytosk.par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hp]
    exact succ_le_of_lt high
  | some g =>
    obtain ⟨_,_,_,_,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨m,b,f⟩ := anchor X hu
      apply f.le h X J ht hu sm ch _ (anc0_par f.above f.earlier.ne par) (.refl d) small
      rintro ⟨hb,eq⟩
      have eb := (mem_children_iff.mp hd).2.symm.trans (mem_children_iff.mp hb).2
      cases eb
      exact hi.ne (bump_e1 eq).symm
    rw [upgraded h hk sm z' zero hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk d
      (anc0_par ha hgk.ne par) (anc0_of_child ch) (mem_children ch).1.ne).2 small

theorem prior_raised_row (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (bl : b < M.length)
    (hd : d ∈ children M i) (hi : entry M 1 i < entry M 1 d) (hz : entry M 2 d = 1) :
    ∀ e ∈ kids (M.take b) d, lev e ≤ (valuation (M.take b)).v d := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨dl,kl⟩ := mem_children (cl_mem_children hk)
  have := H.len
  have := (mem_children hd).1
  have kb := kl
  rw [List.length_take] at kb
  have st := Sibling.take (i:=b) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 kl,lev_psi]
  obtain ⟨R,eq⟩ := short_cl H.std hv (by omega : b ≤ p) (by omega) d
  have hp : k ∈ CL (M.take p) d := by rw [eq];exact List.mem_append_left _ hk
  have high := raised_sub_le (Sibling.take H.std) (hv _ (by omega : p < M.length)).1.1 ht
    (show d ∈ children (M.take p) i by rw [children_take];exact List.mem_filter.mpr ⟨hd,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact hi)
    (by rw [entry_take M 2 (by omega),hz]) hp
  rw [← index_fixed H.std hv bl.le (List.ne_nil_of_mem hk),
    index_fixed H.std hv (by omega) (List.ne_nil_of_mem hp)]
  exact (prior_v_le H.std hv (by omega) (by omega) (by omega)).trans high

theorem no_outrun_below {B D : List T} {v : T} (hb : Row B) (hd : Row D)
    (le : spArg v z (sumN B) ≤ spArg v z (sumN D))
    (low : ∀ e ∈ B, lev e ≤ v) : ¬ Outrun B D := by
  intro win
  obtain ⟨P,l,r,w,e,x,u,b,eq,_,_,_,ge,lt,_⟩ := win.rewrite hb hd le
  exact (ge.trans_lt lt).not_ge (low (psi w e z) (by simp [eq]))


#print axioms raised_sub_le
#print axioms prior_raised_row
#print axioms no_outrun_below
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnThin

/-! # One omega above the current subscript bounds all finite rises -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem Thin.argument (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) {W : T} (hW : isOT W = true)
    (lev : Thin M d) (hd : d < M.length) (hr : rk true d < rk true n)
    (prev : Before M p rk (rk true d)) (hv : add ((valuation M).v d) (omega one) ≤ W) :
    t2B ((valuation M).v d) (valuation M) (CL M d) < Om W := by
  suffices ∀ r i, rk true i < r → Thin M i → i < M.length → rk true i < rk true n →
      Before M p rk (rk true i) → add ((valuation M).v i) (omega one) ≤ W →
      t2B ((valuation M).v i) (valuation M) (CL M i) < Om W by
    exact this _ _ (Nat.lt_succ_self _) lev hd hr prev hv
  intro r
  induction r with
  | zero => intro _ hr;omega
  | succ r ih =>
    intro i hri lev hi hr prev hv
    have ho := (output h hh hi hr).2
    unfold t2B
    change _ < step ((valuation M).v i) z W z z
    refine smaller (isOT_psi_zz hW) ?_ (List.forall_mem_map.mpr ho)
    intro a b hm
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
    have hc := cl_mem_children hk
    have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hk).2
    have hki := (h.rank i hi).2.1 k hc cnt.1 cnt.2
    have hk' := (mem_children hc).2
    have hkv := (h.rank _ hk').1.trans hki
    have hs := lev.bound H h hh prev hc hkv hr
    have hiot := h.sub _ hi ((h.rank i hi).1.trans hr)
    have hlt : (valuation M).v k < W :=
      (hs.trans_lt (add_lt_add_left _ (by decide : one < omega one))).trans_le hv
    have hlim : add ((valuation M).v k) (omega one) ≤ W := by
      have hle := add_le_add_right _ (isOT_add hiot isOT_one) (isOT_omega isOT_one) hs
      rw [add_assoc',show add one (omega one) = omega one by decide] at hle
      exact hle.trans hv
    have he' := (output h hh hk' (hki.trans hr)).1
    rw [he] at he'
    obtain ⟨rfl,rfl,_⟩ := psi.inj he'
    refine ⟨psi_lt_psi_z_iff.mpr (.inl hlt),?_⟩
    intro _ hge _
    have eq := le_of_not_gt
      (fun hl => hge.not_gt (child_below_parent H h hh prev hc hkv hr hl))
    exact ih k (by omega) (lev.descend H.std hc eq) hk' (hki.trans hr)
      (fun nn hlt => prev nn (hlt.trans hki)) hlim


theorem Thin.excludes (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ctx : Trial M p n rk d j t s true)
    (bad : OutputCase M d j t s) (lev : Thin M (j+s))
    (ha : a ∈ CL (M.take (d+t+1)) (d+s)) (h₂ : entry M 2 a ≠ 0) :
    entry M 1 a ≤ entry M 1 (d+s) := by
  by_contra! hlt
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have hc := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children ha
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have hin := ha'
  rw [List.length_take] at hin
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 a := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    exact hlt
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨hc,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum ha (by omega) (by rw [entry_take M 2 (by omega : a < d+t+1)];exact h₂)
  rw [hpar] at hgt
  have harg := lev.argument H h hh (hg.ot_v _ ha') hr ctx.small ctx.prior
    (by rw [bad.equal];exact hgt)
  have hb := counted_floor hc hg ha
  apply bad.reverse.not_ge
  rw [(output h hh hr ctx.small).1,o_cl_eq hc hg hl,← bad.equal]
  apply psi_le_psi_arg
  rw [← bad.equal] at hb
  exact (harg.trans_le hb).le


theorem direct_late (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : d+t ∈ children M (d+s)) : s+1 < t := by
  obtain ⟨high,hz⟩ := direct_high H hv h hh ctx bad ha
  obtain ⟨hu,eb|⟨he,hx,_⟩⟩ := direct_shape H hv h hh ctx bad ha
  · exact (not_bump H hv h ctx bad ha eb).elim
  have g := ctx.window
  have hst := ctx.within
  have := g.before
  have := g.size
  by_contra! hle
  have hy : j+s+1 = j+t := by omega
  rw [hy] at high
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := g.offset H.std
  have := (g.same s hst).1
  have := (g.same s hst).2.1
  have := X.r0p _ _ (mem_children_iff.mp hu).2
  have := X.r0p _ _ (mem_children_iff.mp ha).2
  have := X.z2 (d+t)
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have h₂ : entry M 2 (d+t) ≠ 0 := by omega
  have lev := thin_of_first H.std hz (by rw [hy];omega)
  have hc : d+t ∈ CL (M.take (d+t+1)) (d+s) := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
    · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩
    unfold Counted
    rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1)]
    refine ⟨not_bump H hv h ctx bad ha,?_⟩
    intro huse
    obtain ⟨k,hk,hk'⟩ := (isUpg_take M (by omega : d+t+1 ≤ M.length) _).mp huse.1
    have := upg_le hk'
    obtain ⟨m,hp,hq,ec,_⟩ := upg_spec hk'
    have hpa := par0_of_upgshape hq (e0_of_col ec)
    rw [(mem_children_iff.mp ha).2] at hpa
    cases hpa
    have := par_lt _ _ _ _ hp
    omega
  have := lev.excludes H hv h hh ctx bad hc h₂
  omega

theorem output_window (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s) :
    s+1 < t := by
  have hst := ctx.within
  have g := ctx.window
  have := g.size
  have := g.before
  have hr := active H hv h hh ctx bad
  have hl := g.left_path H.std hst hr
  by_contra! hle
  apply (direct_late H hv h hh ctx bad _).not_ge hle
  obtain ⟨b,hb,ha⟩ := child_toward hl (by omega) (by omega)
  have := ha.le
  have := (mem_children hb).1
  rwa [show d+t = b by omega]

#print axioms output_window
#print axioms Thin.argument
#print axioms Thin.excludes
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

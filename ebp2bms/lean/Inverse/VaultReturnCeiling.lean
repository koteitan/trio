import Inverse.VaultReturnLevel

/-! # Bounding the argument of a level subtree

Only children at the same subscript can rewrite. At those children
the middle row stays level and the argument bound is recursive.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem Level.argument (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) {W : T} (hW : isOT W = true)
    (lev : Level M d) (hd : d < M.length) (hr : rk true d < rk true n)
    (prev : Before M p rk (rk true d)) (hv : (valuation M).v d < W) :
    t2B ((valuation M).v d) (valuation M) (CL M d) < Om W := by
  suffices ∀ r i, rk true i < r → Level M i → i < M.length → rk true i < rk true n →
      Before M p rk (rk true i) → (valuation M).v i < W →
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
    have hs := lev.sub H h hh prev hc hkv hr
    have he' := (output h hh hk' (hki.trans hr)).1
    rw [he] at he'
    obtain ⟨rfl,rfl,_⟩ := psi.inj he'
    refine ⟨psi_lt_psi_z_iff.mpr (.inl (hs.trans_lt hv)),?_⟩
    intro _ hge _
    have eq := (lev.2 _ hc).eq_or_lt.resolve_right
      (fun hl => hge.not_gt (child_below_parent H h hh prev hc hkv hr hl))
    exact ih k (by omega) (lev.descend H.std hc eq) hk' (hki.trans hr)
      (fun nn hlt => prev nn (hlt.trans hki)) (hs.trans_lt hv)

theorem counted_floor {ρ : Valn} (hc : Cons M ρ) (hg : Good3 M ρ) (hk : k ∈ CL M i) :
    Om (ρ.v k) ≤ t2B (ρ.v i) ρ (CL M i) := by
  have hmem := (mem_children (cl_mem_children hk)).2
  have hi := (mem_children (cl_mem_children hk)).1.trans hmem
  obtain ⟨A,B,eq⟩ := List.append_of_mem hk
  have row : Row ((CL M i).map ρ.o) := by
    refine ⟨List.forall_mem_map.mpr ?_,?_⟩
    · exact fun _ h => single_o hc hg (mem_children (cl_mem_children h)).2
    exact (cl_vals hc hg hi).2
  obtain ⟨a,he⟩ := o_psi_sub hc hmem
  rw [sf_ot (hg.ot_v _ hmem)] at he
  have hle : Om (ρ.v k) ≤ ρ.o k := by rw [he];exact psi_le_psi_arg (z_le _)
  unfold t2B
  rw [eq,List.map_append,List.map_cons,he] at row ⊢
  obtain ⟨r,e⟩ := row_append (a:=ρ.v i) row
  rw [e]
  rw [he] at hle
  refine le_trans ?_ (larger r.1 r.2)
  exact (hle.trans (le_add_left_self (r.1 _ List.mem_cons_self).1 _)).trans
    (AT0.add_le_step (r.1 _ List.mem_cons_self).1)

theorem Level.bound (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ctx : Trial M p n rk d j t s true)
    (bad : OutputCase M d j t s) (lev : Level M (j+s))
    (ha : a ∈ CL (M.take (d+t+1)) (d+s)) :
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
  have hgt := v_par1_lt hc hg (Classical.choose_spec (rk_std ht.1 ht.2))
    _ a (d+s) le_rfl ha' (by omega) hpar
  have harg := lev.argument H h hh (hg.ot_v _ ha') hr ctx.small ctx.prior
    (bad.equal.trans_lt hgt)
  have hb := counted_floor hc hg ha
  apply bad.reverse.not_ge
  rw [(output h hh hr ctx.small).1,o_cl_eq hc hg hl,← bad.equal]
  apply psi_le_psi_arg
  rw [← bad.equal] at hb
  exact (harg.trans_le hb).le

theorem direct_high (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : d+t ∈ children M (d+s)) :
    entry M 1 (j+s) < entry M 1 (j+s+1) ∧ entry M 2 (j+s) = 0 := by
  obtain ⟨hu,eb|⟨he,hz,hor⟩⟩ := direct_shape H hv h hh ctx bad ha
  · exact (not_bump H hv h ctx bad ha eb).elim
  have g := ctx.window
  have ht := ctx.within
  have := g.size
  have := g.before
  have hm := (g.same s ht).2.1
  have hb := (g.same s ht).2.2.symm.trans hz
  refine ⟨?_,hb⟩
  by_contra! hle
  have level : Level M (j+s) := ⟨hb,fun _ hk =>
    (child_mid H.std (first_child hu) hk (mem_children hk).1).trans hle⟩
  have hcnt : ¬ d+t ∈ CL (M.take (d+t+1)) (d+s) :=
    fun hc => (show entry M 1 (d+s) < entry M 1 (d+t) by omega).not_ge
      (level.bound H hv h hh ctx bad hc)
  have huse : isUpg (M.take (d+t+1)) (d+t) = true := by
    by_contra hn
    apply hcnt
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
    · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩
    unfold Counted
    rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1)]
    exact ⟨not_bump H hv h ctx bad ha,fun h => hn h.1⟩
  obtain ⟨k,hk,hk'⟩ := (isUpg_take M (by omega : d+t+1 ≤ M.length) _).mp huse
  have := upg_le hk'
  obtain ⟨m,hp,hq,ec,_⟩ := upg_spec hk'
  have hp' := (mem_children_iff.mp ha).2
  have hpa := par0_of_upgshape hq (e0_of_col ec)
  rw [hp'] at hpa
  cases hpa
  have hsk := par_lt _ _ _ _ hp
  have hs' : s+1 < t := by omega
  obtain ⟨u,b,anc⟩ := anchor (sInvXJ_std H.std.1 H.std.2).1
    (show upg M k = some (k+1) by rwa [show k+1 = d+t by omega])
  have hp'' := anc.par
  rw [hp] at hp''
  cases hp''
  have hle' := child_mid H.std (first_child ha) anc.left (mem_children anc.left).1
  have heq := anc.eq
  rw [show k+1 = d+t by omega] at heq
  have : entry M 1 b = entry M 1 (d+t) := congrArg (fun q => q.2.1) heq
  have := (g.same (s+1) hs').2.1
  rw [← Nat.add_assoc,← Nat.add_assoc] at this
  omega

#print axioms Level.argument
#print axioms counted_floor
#print axioms direct_high
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

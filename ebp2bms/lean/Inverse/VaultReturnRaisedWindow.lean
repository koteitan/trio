import Inverse.VaultReturnEcho

/-! # A raised comparison still agrees through its first child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem OutputFailure.short (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    (ha : a ∈ CL (M.take (d+t+1)) (d+s)) (hlt : entry M 1 (d+s) < entry M 1 a)
    (lev : Level M (j+s) ∨ Thin M (j+s) ∧ entry M 2 a ≠ 0) : False := by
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
  have harg : t2B ((valuation M).v (j+s)) (valuation M) (CL M (j+s)) <
      Om ((valuation (M.take (d+t+1))).v a) := by
    rcases lev with lev|⟨lev,h₂⟩
    · have hgt := v_par1_lt hc hg (Classical.choose_spec (rk_std ht.1 ht.2))
        _ a (d+s) le_rfl ha' (by omega) hpar
      exact lev.argument H h hh (hg.ot_v _ ha') hr ctx.small ctx.prior
        (bad.equal.trans_lt hgt)
    have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
        (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
      ⟨hc,Classical.choose_spec (rk_std ht.1 ht.2),hl,
        fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
    have hgt := ready.minimum ha (by omega) (by rw [entry_take M 2 (by omega : a < d+t+1)];exact h₂)
    rw [hpar] at hgt
    exact lev.argument H h hh (hg.ot_v _ ha') hr ctx.small ctx.prior
      (by rw [bad.equal];exact hgt)
  have hb := counted_floor hc hg ha
  rw [← bad.equal] at hb
  apply bad.failure
  suffices (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) from
    ⟨this.le,fun _ _ => this⟩
  rw [(output h hh hr ctx.small).1,o_cl_eq hc hg hl,← bad.equal]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,harg.trans_le hb⟩)

theorem OutputFailure.direct_right (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    (ha : d+t ∈ children M (d+s)) (hc : d+t ∈ CL (M.take (d+t+1)) (d+s)) :
    j+t ∈ children M (j+s) := by
  have hr : Anc0 M (j+s) (j+t) := by
    rcases bad.rows with eq|need
    · by_contra stop
      exact (lt_irrefl _) ((Chain.matched_row H hv ctx.window ctx.within stop eq).2 _ hc).1
    exact Stage.need_path H hv h hh ctx need
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := g.offset H.std
  have h₀ := (g.same s ctx.within).1
  have h₁ := (g.same s ctx.within).2.1
  have ha' := (mem_children_iff.mp ha).2
  have := X.r0p _ _ ha'
  have := X.r1s _ _ ha'
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have := anc0_e0_lt hr (by omega)
  have hu : j+t ∈ children M (j+s) := by
    obtain ⟨b,hb,hb'⟩ := child_toward hr (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hb).2
    by_cases e : b = j+t
    · rwa [← e]
    have := anc0_e0_lt hb' e
    omega
  exact hu

theorem OutputFailure.late (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) :
    s+1 < t ∧ entry M 1 (j+s) < entry M 1 (j+s+1) := by
  obtain ⟨hz,c,hc,path,he⟩ := bad.first H hv h hh ctx sharp
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have hsc := (mem_children hc).1
  have hct := path.le
  have late : s+1 < t := by
    by_contra! le
    have hy : j+s+1 = j+t := by omega
    obtain rfl : c = d+t := by omega
    have ha : d+t ∈ CL (M.take (d+t+1)) (d+s) := by
      refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
      · rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
      unfold Counted
      rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1)]
      refine ⟨fun e => by have := bump_e1 e;omega,?_⟩
      intro huse
      obtain ⟨k,hk,hk'⟩ := (isUpg_take M (by omega : d+t+1 ≤ M.length) _).mp huse.1
      have := upg_le hk'
      obtain ⟨m,hp,hq,ec,_⟩ := upg_spec hk'
      have hpa := par0_of_upgshape hq (e0_of_col ec)
      rw [(mem_children_iff.mp hc).2] at hpa
      cases hpa
      have := par_lt _ _ _ _ hp
      omega
    have hu := bad.direct_right H hv h hh ctx hc ha
    apply bad.short H hv h hh ctx ha (by omega)
    by_cases low : entry M 1 (j+t) ≤ entry M 1 (j+s)
    · left
      refine ⟨hz,fun k hk => (child_mid H.std hu hk ?_).trans low⟩
      have := (mem_children hk).1
      omega
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := g.offset H.std
    have := (g.same s ctx.within).1
    have := (g.same s ctx.within).2.1
    have := X.r0p _ _ (mem_children_iff.mp hu).2
    have := X.r0p _ _ (mem_children_iff.mp hc).2
    have := X.z2 (d+t)
    have ht := g.drop
    rw [entry_col M (j+t)] at ht
    simp only [TRIO.collt] at ht
    exact .inr ⟨thin_of_first H.std hz (by rw [hy];omega),by omega⟩
  have hm := child_mid H.std (first_child hc) hc hsc
  have := (g.same s ctx.within).2.1
  have heq := (g.same (s+1) late).2.1
  rw [← Nat.add_assoc,← Nat.add_assoc] at heq
  exact ⟨late,by omega⟩

#print axioms OutputFailure.late
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

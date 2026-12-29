import Inverse.VaultReturnFence

/-! # Strict comparison of subscripts from an internal term or an active bump -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt

theorem Stage.strict_by_term (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (sharp : Sharp M rk (rk false (j+s)))
    (v : BumpAt M p n rk (j+s))
    (active : ∃ c ∈ bumps (M.take (d+t)) (d+s),
      term M (shk d (j-d) c) < term (M.take (d+t+1)) c)
    (pl : Pieces (RowsAt (M.take (d+t+1)) (d+s))) :
    weight (RowsAt M (j+s)) < weight (RowsAt (M.take (d+t+1)) (d+s)) := by
  have g := ctx.window
  have hst := ctx.within
  have := g.before
  have := g.size
  let A := bumps (M.take (d+t)) (d+s)
  let f := term (M.take (d+t+1))
  let w := term M ∘ shk d (j-d)
  obtain ⟨L,left⟩ := bumps_extend (by omega : d+s < d+t) (M.take (d+t+1))
  rw [List.take_take,min_eq_left (by omega)] at left
  obtain ⟨R,right⟩ := bumps_extend (by omega : j+s < j+t) M
  rw [common_bumps g hst] at right
  have hL : ∀ x ∈ one :: (bumps (M.take (d+t+1)) (d+s)).map f, Single x := by
    have ht := pl.terms
    rw [RowsAt,blocks,List.map_map] at ht
    exact ht
  have hR := v.terms H hv h hh sharp
  have cmp (c) (hc : c ∈ A) : w c ≤ f c := by
    obtain ⟨hm,ec⟩ := mem_bumps.mp hc
    obtain ⟨hl,hl'⟩ := mem_children hm
    rw [List.length_take] at hl'
    rw [children_take,List.mem_filter] at hm
    rw [col_take M (by omega : c < d+t),bump_take M (by omega : d+s < d+t)] at ec
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
    have e : shk d (j-d) (d+u) = j+u := by rw [shk,if_pos (by omega)];omega
    have hb : Under M (j+s) (j+u) := by
      apply mem_bumps.mp
      rw [right,← e]
      exact List.mem_append_left _ (List.mem_map_of_mem hc)
    have hb' : Under (M.take (d+t+1)) (d+s) (d+u) := by
      apply mem_bumps.mp
      rw [left]
      exact List.mem_append_left _ hc
    obtain ⟨le,_⟩ := RowCut.at_bump H hv h hh ctx v sharp (by omega : u < t) ⟨hm.1,ec⟩ hb
    have hr := isOT_sumN _ (fun _ ht => ((v.row H hv h hh hb).1 _ ht).1)
    have hl := isOT_sumN (rowAt (M.take (d+t+1)) (d+u))
      (fun _ ht => (pl _ (List.mem_map_of_mem (mem_bumps.mpr hb')) _ ht).1)
    unfold w f
    rw [Function.comp_apply,e]
    exact omega_le_omegaO hr hl le
  obtain ⟨c,hc,path⟩ := active
  rw [weight_formula,weight_formula]
  have hR' : ∀ x ∈ one :: (bumps M (j+s)).map (term M), Single x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨rfl,z,z,rfl⟩
    exact hR.1 _ hx
  apply omega_lt_omega (isOT_sumN _ (fun _ ht => (hR' _ ht).1))
    (isOT_sumN _ (fun _ ht => (hL _ ht).1))
  rw [left,List.map_append] at hL ⊢
  rw [right,List.map_append,List.map_map] at hR ⊢
  exact (leading_one hL hR (fun _ h => cmp _ h) ⟨c,hc,path⟩)

theorem Stage.strict_weight_call (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (sharp : Sharp M rk (rk false (j+s)))
    (hb : Under M (d+s) b) (path : Anc0 M b (d+t) ∨
      b < d+t ∧ term M (shk d (j-d) b) < term (M.take (d+t+1)) b) :
    (valuation M).v (j+s) < (valuation (M.take (d+t+1))).v (d+s) := by
  obtain ⟨ha,eb⟩ := hb
  have g := ctx.window
  have hst := ctx.within
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hz := X.loc.2.2.1 _ _ ha eb
  have h₁ : entry M 1 (j+s) ≠ 0 := by
    rw [← (g.same s hst).2.1]
    exact fun h => (X.r12 _ h).symm.trans hz |> Nat.zero_ne_one
  have h₂ : entry M 2 (j+s) ≠ 0 := by rw [← (g.same s hst).2.2,hz];decide
  have hr := ctx.small
  have hl := g.size
  have hdj := g.before
  have hM : j+s < M.length := by omega
  have hk := ((h.rank _ hM).2.2 h₁).2.2 h₂
  have hp : Pieces (blocks M (valuation M) (j+s)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((hk c hc hb k hm).trans hr),o_psi_form h.cons (mem_children hm).2⟩)
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hL : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hrows := g.same s hst
  have hr' : isOT (bumpW M (valuation M) (j+s)) = true := by rw [bump_weight hp];exact hp.ot
  have pr : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o hc hg (mem_children hm).2)
  have hle : bumpW M (valuation M) (j+s) <
      bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
    by_cases lt : b < d+t
    · have v : BumpAt M p n rk (j+s) :=
        ⟨h₁,by rw [← (g.same s hst).2.2,hz],hr,ctx.prior,ctx.lower⟩
      have mem : b ∈ bumps (M.take (d+t)) (d+s) := by
        refine mem_bumps.mpr ⟨?_,?_⟩
        · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true lt⟩
        rw [col_take M lt,bump_take M (by omega : d+s < d+t)]
        exact eb
      rw [bump_weight hp,bump_weight pr]
      rcases path with path|⟨_,lt'⟩
      · exact ctx.strict_rows H hv h hh sharp v ⟨b,mem,path⟩ pr
      exact ctx.strict_by_term H hv h hh sharp v ⟨b,mem,lt'⟩ pr
    have eq : b = d+t := (path.resolve_right (fun h => lt h.1)).le.antisymm (by omega)
    subst b
    have hn : ¬ New M (j+s) (j+t) := by
      intro hn
      have := Chain.weight_depth H.std g hst hn
      have := e0_of_col eb
      omega
    exact Chain.strict_weight H.std hv g hst ha eb hn hp (by
      intro c hc hb k hm a hsa hat heq
      have ht := hk c hc hb k hm
      rw [show k = j+(a-d) by omega] at ht ⊢
      have aux : (valuation M).o (j+(a-d)) ≤ (valuation (M.take (d+t+1))).o (d+(a-d)) :=
        ctx.inside true (a-d) (by omega) ht
      rwa [show d+(a-d) = a by omega] at aux)
  have ol : isOT (bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) = true := by
    rw [bump_weight pr]
    exact pr.ot
  unfold bumpW at hr' ol
  have hopt := opt h hM hr
  have eq := g.parents H.std hv hst
  rw [(h.cons _ hM).2,(hc _ hL).2,vRhs,vRhs,
    entry_take M 1 (by omega : d+s < d+t+1),entry_take M 2 (by omega : d+s < d+t+1),
    hrows.2.1,hrows.2.2,if_neg h₁,if_neg h₂,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add hopt hr'),eq,sf_ot (isOT_add (vOpt_ot hg hL) ol)]
  exact add_lt_add_left _ hle




#print axioms Stage.strict_weight_call
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

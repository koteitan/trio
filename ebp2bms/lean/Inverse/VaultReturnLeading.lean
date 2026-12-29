import Inverse.VaultReturnCousins

/-! # The first grandchildren must tie at a minimal reversal

The comparison uses all windows below the current rank. A grandchild
at a lower middle level loses by its subscript. At the same level
one can move to the first grandchild even across a bump boundary.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


def RowsAt (M : Mat) (y : Nat) := blocks M (valuation M) y

theorem Stage.weights (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (ctx : Stage M p n rk d j t s false)
    (bad : WeightCase M d j t s) :
    Pieces (RowsAt (M.take (d+t+1)) (d+s)) ∧ Pieces (RowsAt M (j+s)) ∧
    weight (RowsAt (M.take (d+t+1)) (d+s)) < weight (RowsAt M (j+s)) := by
  have g := ctx.window
  have hr := ctx.small
  have hst := ctx.within
  have h₁ := bad.positive
  have h₂ : entry M 2 (j+s) ≠ 0 := by have := bad.bottom;omega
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
  refine ⟨pr,hp,?_⟩
  by_contra! le
  apply bad.reverse.not_ge
  have hle : bumpW M (valuation M) (j+s) ≤ bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
    rw [bump_weight hp,bump_weight pr]
    exact le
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
  exact add_le_add_left _ hle


theorem Stage.lower_grand (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false)
    (h₁ : entry M 1 (j+s) ≠ 0) (h₂ : entry M 2 (j+s) = 1)
    (hb : b ∈ children M (d+s)) (eb : col M b = bump M (d+s))
    (ha : a ∈ children M b) (hal : a < d+t+1)
    (hc : c ∈ children M (j+s)) (ec : col M c = bump M (j+s))
    (hk : k ∈ children M c) (hlt : entry M 1 k < entry M 1 a) :
    (valuation M).o k < (valuation (M.take (d+t+1))).o a := by
  have g := ctx.window
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hr := ctx.small
  have := ctx.within
  have := g.before
  have := g.size
  have hmid := (g.same s ctx.within).2.1
  have hey := bump_e1 ec
  have hex := bump_e1 eb
  have hba := (mem_children ha).1
  have hxa := (mem_children ha).2
  have hxb := (mem_children hb).1
  have hka := (mem_children hk).2
  have hle := X.loc.2.1 b a (e2_of_col eb) ha
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 a)
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hma := anc0_of_par M 1 m a hp
  have hmb := anc0_par hma (par_lt _ _ _ _ hp).ne (mem_children_iff.mp ha).2
  have hmx := anc0_par hmb (by intro e;subst m;omega) (mem_children_iff.mp hb).2
  have hmx' : m < d+s := lt_of_le_of_ne hmx.le (by intro e;subst m;omega)
  have hxa' := (anc0_of_child hb).trans (anc0_of_child ha)
  have hw := (le1_window hxa hma).mp (le1_par1_up
    (le1_self ((par_lt _ _ _ _ hp).trans hxa)) hp hxa)
  have hg := (le1_window (hxb.trans (mem_children hb).2) hmx).mpr
    (fun u hu hv hn => hw u hu (hv.trans hxa') hn)
  obtain ⟨m',hg',he',hv'⟩ := g.guard H.std hv ctx.within hg hmx'
  have hgt := strict_ancestor H.std hv hal (by omega) hp
  have rank := ((h.rank _ (by omega : j+s < M.length)).2.2 h₁).2.2 (by omega) c hc ec k hk
  have hrv := (h.rank _ hka).1.trans rank
  have hmc := (middle_ancestor hg').trans (anc0_of_child hc)
  have hlim : (valuation M).v k ≤ (valuation M).v m' := by
    apply ceiling H h hh ctx.prior ((guard_rank h.rank hg').trans_lt hr) hmc ec hk hrv hr
      (by omega) (by omega)
    intro r ha' hn hl
    have hry := anc0_par (anc0_par ha' hn (mem_children_iff.mp hk).2)
      (by intro e;subst r;omega) (mem_children_iff.mp hc).2
    exact earlier_of_guard hg' hry (by omega)
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : a < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨u,hu⟩ := o_psi_sub (consistent ht.1 ht.2) hl
  obtain ⟨v,hv''⟩ := o_psi_sub h.cons hka
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl)] at hu
  rw [sf_ot (h.sub _ hka (hrv.trans hr))] at hv''
  rw [hu,hv'']
  exact psi_lt_psi_z_iff.mpr (.inl ((hlim.trans_eq hv').trans_lt hgt))

theorem Stage.leading (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (bad : WeightCase M d j t s) :
    Front M (d+s) ∧ Front M (j+s) ∧ s+2 < t ∧
    (valuation M).o (j+s+2) = (valuation (M.take (d+t+1))).o (d+s+2) := by
  have g := ctx.window
  have := g.size
  have := g.before
  obtain ⟨fl,hgap⟩ := Chain.left_front H.std g ctx.within bad.new
  have hf : Front (M.take (d+t+1)) (d+s) := by
    refine ⟨?_,?_,?_⟩
    · rw [children_take,List.mem_filter]
      exact ⟨fl.first,decide_eq_true (by omega)⟩
    · rw [col_take M (by omega : d+s+1 < d+t+1),bump_take M (by omega : d+s < d+t+1)]
      exact fl.bumpCol
    rw [children_take,List.mem_filter]
    exact ⟨fl.grand,decide_eq_true (by omega)⟩
  have exists_ge : ∃ c ∈ children M (j+s), col M c = bump M (j+s) ∧ ∃ k ∈ children M c,
      (valuation (M.take (d+t+1))).o (d+s+2) ≤ (valuation M).o k := by
    by_contra! hgt
    obtain ⟨hL,hR,hlt⟩ := ctx.weights H hv h bad
    apply hlt.not_ge
    apply weight_le hL hR
    unfold RowsAt
    obtain ⟨L,R,he⟩ := hf.blocks_cons (valuation (M.take (d+t+1)))
    right
    rw [he]
    refine ⟨[],_,_,_,rfl,rfl,?_⟩
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hc
    refine ⟨[],_,_,_,rfl,rfl,?_⟩
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact hgt c hm (of_decide_eq_true hb) k hk
  obtain ⟨c,hc,ec,k,hk,hge⟩ := exists_ge
  obtain ⟨fr,hm⟩ := front_of H.std hc ec hk
  have hsub : entry M 1 (d+s+2) ≤ entry M 1 k :=
    le_of_not_gt (fun hlt => hge.not_gt (Stage.lower_grand H hv h hh ctx bad.positive bad.bottom
      fl.first fl.bumpCol fl.grand (by omega) hc ec hk hlt))
  have hl : s+2 < t := by
    apply lt_of_le_of_ne hgap
    intro e
    subst t
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have ht := g.drop
    rw [entry_col M (j+(s+2))] at ht
    simp only [TRIO.collt,← Nat.add_assoc] at ht
    have := g.offset H.std
    have := (g.same s ctx.within).1
    have := grand_bottom H.std fl
    have := X.r0p _ _ (mem_children_iff.mp fl.grand).2
    have := X.r0p _ _ (mem_children_iff.mp fr.grand).2
    have := e0_of_col fl.bumpCol
    have := e0_of_col fr.bumpCol
    omega
  have eq := (g.same _ hl).2.1
  rw [← Nat.add_assoc,← Nat.add_assoc] at eq
  have hle := hge.trans (grand_le_first H hv h hh ctx.lower ctx.small bad.positive bad.bottom
    hc ec hk (hm.antisymm (by omega)))
  have rank := ((h.rank _ (by omega : j+s < M.length)).2.2 bad.positive).2.2
    (by have := bad.bottom;omega) _ fr.first fr.bumpCol _ fr.grand
  rw [Nat.add_assoc,Nat.add_assoc] at hle
  rw [Nat.add_assoc] at rank
  refine ⟨fl,fr,hl,?_⟩
  rw [Nat.add_assoc,Nat.add_assoc]
  exact le_antisymm (ctx.inside true _ hl rank) hle

#print axioms Stage.leading
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

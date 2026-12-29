import Inverse.VaultReturnGuard

/-! # A reversal of weights must pass the first grandchild

A new bump input puts the difference under a bump. The left
difference must be strictly deeper than a child. At the first
grandchild a drop could only be a drop of the middle label.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem before_bump (hs : standard M) (hc : c ∈ children M y) (he : col M c = bump M y)
    (hb : b ∈ children M y) (hbc : b ≤ c) : col M b = bump M y := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hcol := AQS.sib_colLe X.loc.1 hb hc hbc
  have := X.r0p _ _ (mem_children_iff.mp hb).2
  have := X.loc.2.1 _ _ (X.loc.2.2.1 _ _ hc he) hb
  have := X.z2 b
  rw [he,entry_col M b] at hcol
  rw [entry_col M b]
  unfold bump at hcol ⊢
  simp only [colLe,Prod.mk.injEq] at hcol ⊢
  omega

theorem new_path (hs : standard M) (h : New M y u) (hy : y < u) (hl : u < M.length) :
    ∃ b ∈ children M y, col M b = bump M y ∧ Anc0 M b u := by
  obtain ⟨c,hc,he,hc'|⟨k,hk,hk'⟩⟩ := h
  · obtain ⟨b,hb,ha⟩ := child_toward (anc_between (anc0_of_child hc) u hy.le hc') hy.ne hl
    exact ⟨b,hb,before_bump hs hc he hb (ha.le.trans hc'),ha⟩
  by_cases hu : c ≤ u
  · exact ⟨c,hc,he,anc_between (anc0_of_child hk) u hu hk'⟩
  obtain ⟨b,hb,ha⟩ := child_toward (anc_between (anc0_of_child hc) u hy.le (by omega)) hy.ne hl
  exact ⟨b,hb,before_bump hs hc he hb (by have := ha.le;omega),ha⟩

theorem Split.offset (g : Split M d j t) (hs : standard M) :
    entry M 0 d ≤ entry M 0 j := by
  rcases g.origin with ⟨i,hd,hj,_⟩|⟨f,_⟩
  · have X := (sInvXJ_std hs.1 hs.2).1
    rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2]
  exact (anc0_e0_lt f.path g.before.ne).le

theorem Split.left_path (g : Split M d j t) (hs : standard M) (hst : s < t)
    (hr : Anc0 M (j+s) (j+t)) : Anc0 M (d+s) (d+t) := by
  have h₀ := (g.same s hst).1
  apply path_of_depth (by omega)
  intro a ha ha'
  rcases lt_or_eq_of_le ha' with hlt|heq
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
    have := (g.same r (by omega)).1
    have := anc0_interval hr (j+r) (by omega) (by omega)
    omega
  subst a
  have := anc0_e0_lt hr (by omega)
  have := g.offset hs
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  omega

theorem weight_depth (hs : standard M) (g : Split M d j t) (hst : s < t)
    (h : New M (j+s) (j+t)) : entry M 0 (d+s) + 1 < entry M 0 (d+t) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have := g.before
  have := g.offset hs
  obtain ⟨h₀,h₁,h₂⟩ := g.same s hst
  obtain ⟨b,hb,he,ha⟩ := new_path hs h (by omega) hl
  have hdepth := e0_of_col he
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  by_cases hne : b ≠ j+t
  · have := anc0_e0_lt ha hne
    omega
  push Not at hne
  subst b
  have := X.loc.2.2.1 _ _ hb he
  have := e1_of_col he
  have := e2_of_col he
  by_contra! hle
  have hp : d+t ∈ children M (d+s) := by
    have hs' := g.left_path hs hst (anc0_of_child hb)
    obtain ⟨a,hh,ha⟩ := child_toward hs' (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hh).2
    by_cases e : a = d+t
    · rwa [← e]
    have := anc0_e0_lt ha e
    omega
  have := X.loc.2.1 _ _ (by omega : entry M 2 (d+s) = 1) hp
  have := X.z2 (d+t)
  omega

theorem left_front (hs : standard M) (g : Split M d j t) (hst : s < t)
    (h : New M (j+s) (j+t)) : Front M (d+s) ∧ s+2 ≤ t := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have := g.before
  have H := weight_depth hs g hst h
  obtain ⟨b,hb,he,ha⟩ := new_path hs h (by omega) hl
  have hr := (anc0_of_child hb).trans ha
  have hs' := g.left_path hs hst hr
  obtain ⟨c,hc,hca⟩ := child_toward hs' (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  have hxc := (mem_children hc).1
  have hct : c < d+t := lt_of_le_of_ne hca.le (by intro e;subst c;omega)
  have hcr := g.inserted (by omega : d ≤ d+s) hc hct
  have hshift : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  rw [hshift] at hcr
  have hcb : shk d (j-d) c ≤ b := by
    by_contra! hlt
    exact not_anc_sib hb hcr.1 hlt.ne (anc_between ha _ hlt.le hcr.2.le)
  have eh := (g.raised (by omega : d ≤ d+s) (by omega) (by omega : d ≤ c) hct)
  rw [hshift] at eh
  obtain ⟨k,hk,_⟩ := child_toward hca hct.ne (by omega)
  exact ⟨(front_of hs hc (eh.mp (before_bump hs hb he hcr.1 hcb)) hk).1,by omega⟩

theorem grand_bottom (hs : standard M) (f : Front M x) : entry M 2 (x+2) = 0 := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  by_contra hn
  have := J _ _ hn (mem_children_iff.mp f.grand).2
  have := bump_e1 f.bumpCol
  exact hn (X.loc.2.2.2 _ _ _ f.first f.bumpCol f.grand (by omega)).1

theorem WeightCase.witness (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (ctx : Trial M p n rk d j t s false)
    (bad : WeightCase M d j t s) (fl : Front M (d+s)) (hgap : s+2 ≤ t) :
    ∃ c ∈ children M (j+s), col M c = bump M (j+s) ∧ ∃ k ∈ children M c,
      (valuation (M.take (d+t+1))).o (d+s+2) ≤ (valuation M).o k := by
  by_contra! hgt
  apply bad.reverse.not_ge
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
  have hf : Front (M.take (d+t+1)) (d+s) := by
    refine ⟨?_,?_,?_⟩
    · rw [children_take,List.mem_filter]
      exact ⟨fl.first,decide_eq_true (by omega)⟩
    · rw [col_take M (by omega : d+s+1 < d+t+1),bump_take M (by omega : d+s < d+t+1)]
      exact fl.bumpCol
    rw [children_take,List.mem_filter]
    exact ⟨fl.grand,decide_eq_true (by omega)⟩
  have dom : Dominates (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s))
      (blocks M (valuation M) (j+s)) := by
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
  have hle : bumpW M (valuation M) (j+s) ≤ bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
    rw [bump_weight hp,bump_weight pr]
    exact weight_le pr hp dom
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


/-- At least three positions agree starting at a failed weight
comparison. In particular the first grandchild belongs to both cuts. -/
theorem weight_window (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s false) (bad : WeightCase M d j t s) :
    Front M (d+s) ∧ Front M (j+s) ∧ s+2 < t := by
  have g := ctx.window
  obtain ⟨fl,hl⟩ := left_front H.std g ctx.within bad.new
  obtain ⟨c,hc,ec,k,hk,hge⟩ := bad.witness H hv h ctx fl hl
  obtain ⟨fr,hm⟩ := front_of H.std hc ec hk
  have hsub : entry M 1 (d+s+2) ≤ entry M 1 k :=
    le_of_not_gt (fun hlt => hge.not_gt (lower_grand H hv h hh ctx bad.positive bad.bottom
      fl.first fl.bumpCol fl.grand (by omega) hc ec hk hlt))
  refine ⟨fl,fr,lt_of_le_of_ne hl ?_⟩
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

#print axioms left_front
#print axioms weight_window
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

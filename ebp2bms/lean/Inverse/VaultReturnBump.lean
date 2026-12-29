import Inverse.VaultReturnActive

/-! # A bump as the first differing column

When the left cut appends a bump child, the right cut cannot
acquire any more inputs to the subscript. The final empty row on
the left strictly increases the weight even after the comparison
of all earlier grandchildren.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem extra_bump {N : Mat} {σ : Valn} (hl : a+1 = N.length)
    (ha : a ∈ children N x) (he : col N a = bump N x)
    (hp : Pieces (blocks N σ x)) : bumpW (N.take a) σ x < bumpW N σ x := by
  have hx := (mem_children ha).1
  have heq : blocks N σ x = blocks (N.take a) σ x ++ [(children N a).map σ.o] := by
    have app : children N x = children (N.take a) x ++ [a] := by
      rw [children_take]
      exact children_split_x hl ha
    unfold blocks
    rw [app,List.filter_append,List.map_append]
    congr 1
    · have filt : (children (N.take a) x).filter (fun c => decide (col N c = bump N x)) =
          (children (N.take a) x).filter (fun c => decide (col (N.take a) c = bump (N.take a) x)) := by
        apply List.filter_congr
        intro c hc
        rw [children_take,List.mem_filter] at hc
        rw [col_take N (of_decide_eq_true hc.2 : c < a),bump_take N hx]
      rw [filt]
      apply List.map_congr_left
      intro c hc
      have hh := (List.mem_filter.mp hc).1
      rw [children_take,List.mem_filter] at hh
      have lt : c < a := of_decide_eq_true hh.2
      rw [children_take,List.filter_eq_self.mpr]
      intro k hk
      exact decide_eq_true (ASib.child_lt_next_sib hh.1 ha lt hk)
    · simp [he]
  have hp' : Pieces (blocks (N.take a) σ x) :=
    fun r hr => hp r (by rw [heq];exact List.mem_append_left _ hr)
  rw [bump_weight hp',bump_weight hp]
  apply omega_lt_omega (isOT_sumN _ (fun _ h => (hp'.terms _ h).1))
    (isOT_sumN _ (fun _ h => (hp.terms _ h).1))
  apply sum_strict _ hp.terms hp'.terms
  rw [heq,List.map_append,List.map_singleton]
  exact ⟨_,_,[],[],rfl,(List.append_nil _).symm,by simp⟩

theorem strict_weight (hs : standard M) (hv : Prior M) (g : Split M d j t) (hst : s < t)
    (ha : d+t ∈ children M (d+s)) (eb : col M (d+t) = bump M (d+s))
    (hn : ¬ New M (j+s) (j+t)) (hpieces : Pieces (blocks M (valuation M) (j+s)))
    (ih : ∀ c ∈ children M (j+s), col M c = bump M (j+s) → ∀ k ∈ children M c,
      ∀ a, d+s < a → a < d+t → k = a+(j-d) →
      (valuation M).o k ≤ (valuation (M.take (d+t+1))).o a) :
    bumpW M (valuation M) (j+s) < bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
  have hdj := g.before
  have hl := g.size
  have heq : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  have hblocks := g.blocks_eq (by omega : d ≤ d+s) (by omega) (valuation M)
  rw [heq,← unchanged hn (by omega)] at hblocks
  have hp := (hv (d+t+1) (by omega)).1.1
  let ρ := pullback d (j-d) (valuation M)
  have he : bumpW M (valuation M) (j+s) = bumpW (M.take (d+t)) ρ (d+s) := by
    rw [bump_weight hpieces,hblocks]
    exact (bump_weight (by rw [← hblocks];exact hpieces)).symm
  rw [he]
  have old : (M.take (d+t+1)).take (d+t) = M.take (d+t) := by rw [List.take_take,min_eq_left (by omega)]
  have step (c) (hc : c ∈ children (M.take (d+t+1)) (d+s)) (hc' : c < d+t)
      (hb : col (M.take (d+t+1)) c = bump (M.take (d+t+1)) (d+s))
      (k) (hk : k ∈ children (M.take (d+t+1)) c) (hk' : k < d+t) :
      ρ.o k ≤ (valuation (M.take (d+t+1))).o k ∧ isOT (ρ.o k) = true := by
    rw [children_take,List.mem_filter] at hc hk
    have hxc := (mem_children hc.1).1
    have hck := (mem_children hk.1).1
    have hcl := (mem_children hc.1).2
    have hdc := g.inserted (by omega : d ≤ d+s) hc.1 hc'
    have hdk := g.inserted (by omega : d ≤ c) hk.1 hk'
    rw [heq] at hdc
    rw [col_take M (by omega : c < d+t+1),bump_take M (by omega : d+s < d+t+1)] at hb
    have hbc := (g.raised (by omega : d ≤ d+s) (by omega) (by omega : d ≤ c) hc').mpr hb
    rw [heq] at hbc
    exact ⟨ih _ hdc.1 hbc _ hdk.1 k (by omega) hk' (if_pos (by omega : d ≤ k)),
      (pieces_iff.mp hpieces _ hdc.1 hbc _ hdk.1).1⟩

  let σ := valuation (M.take (d+t+1))
  have ho : ∀ j ∈ children (M.take (d+t)) (d+s), col (M.take (d+t)) j = bump (M.take (d+t)) (d+s) →
      ∀ k ∈ children (M.take (d+t)) j, isOT (σ.o k) = true := by
    intro _ _ _ k hk
    have hl := (mem_children hk).2
    rw [List.length_take] at hl
    exact hp.ot_o k (by rw [List.length_take];omega)
  have comp : bumpW (M.take (d+t)) ρ (d+s) ≤ bumpW (M.take (d+t)) σ (d+s) := by
    have aux (c) (hc : c ∈ children (M.take (d+t)) (d+s)) (hc' : c < d+t)
        (hb : col (M.take (d+t)) c = bump (M.take (d+t)) (d+s))
        (k) (hk : k ∈ children (M.take (d+t)) c) (hk' : k < d+t) :
        ρ.o k ≤ σ.o k ∧ isOT (ρ.o k) = true := by
      rw [children_take,List.mem_filter] at hc hk
      rw [col_take M hc',bump_take M (by omega : d+s < d+t)] at hb
      apply step c _ hc' _ k _ hk'
      · rw [children_take,List.mem_filter];exact ⟨hc.1,decide_eq_true (by omega)⟩
      · rw [col_take M (by omega : c < d+t+1),bump_take M (by omega : d+s < d+t+1),hb]
      rw [children_take,List.mem_filter];exact ⟨hk.1,decide_eq_true (by omega)⟩
    have h := bumpW_prefix_le_full (N:=M.take (d+t)) (τ:=ρ)
      (σ:=σ) (by omega : d+s < d+t)
      (fun c hc l b k hk l' => (aux c hc l b k hk l').1)
      (fun c hc l b k hk l' => (aux c hc l b k hk l').2) ho
    rw [List.take_take,min_self] at h
    exact h.1
  apply comp.trans_lt
  rw [← old]
  apply extra_bump (by rw [List.length_take];omega)
  · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩
  · rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1),eb]
  apply pieces_iff.mpr
  intro _ _ _ k hk
  exact ⟨hp.ot_o _ (mem_children hk).2,o_psi_form (consistent (Sibling.take hs).1 (Sibling.take hs).2) (mem_children hk).2⟩

theorem not_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (ctx : Trial M p n rk d j t s true)
    (bad : OutputCase M d j t s) (ha : d+t ∈ children M (d+s)) :
    col M (d+t) ≠ bump M (d+s) := by
  intro eb
  have g := ctx.window
  have hst := ctx.within
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hz := X.loc.2.2.1 _ _ ha eb
  have h₁ : entry M 1 (j+s) ≠ 0 := by
    rw [← (g.same s hst).2.1]
    exact fun h => (X.r12 _ h).symm.trans hz |> Nat.zero_ne_one
  have h₂ : entry M 2 (j+s) ≠ 0 := by rw [← (g.same s hst).2.2,hz];decide
  have hn : ¬ New M (j+s) (j+t) := by
    intro hn
    have := weight_depth H.std g hst hn
    have := e0_of_col eb
    omega
  have hi : rk false (j+s) < rk true (j+s) :=
    (h.rank _ (by have := g.size;omega : j+s < M.length)).1
  have hr := hi.trans ctx.small
  have hl := g.size
  have hdj := g.before
  have hM : j+s < M.length := by omega
  have hk := ((h.rank _ hM).2.2 h₁).2.2 h₂
  have hp : Pieces (blocks M (valuation M) (j+s)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((hk c hc hb k hm).trans hr),o_psi_form h.cons (mem_children hm).2⟩)
  have hle := strict_weight H.std hv g hst ha eb hn hp (by
    intro c hc hb k hm a hsa hat heq
    have ht := hk c hc hb k hm
    rw [show k = j+(a-d) by omega] at ht ⊢
    have aux : (valuation M).o (j+(a-d)) ≤ (valuation (M.take (d+t+1))).o (d+(a-d)) :=
      ctx.inside true (a-d) (by omega) (ht.trans hi)
    rwa [show d+(a-d) = a by omega] at aux)
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hL : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hrows := g.same s hst
  have hr' : isOT (bumpW M (valuation M) (j+s)) = true := by rw [bump_weight hp];exact hp.ot
  have pr : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o hc hg (mem_children hm).2)
  have ol : isOT (bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) = true := by
    rw [bump_weight pr]
    exact pr.ot
  unfold bumpW at hr' ol
  have hopt := opt h hM hr
  have eq := g.parents H.std hv hst
  apply bad.equal.not_lt
  rw [(h.cons _ hM).2,(hc _ hL).2,vRhs,vRhs,
    entry_take M 1 (by omega : d+s < d+t+1),entry_take M 2 (by omega : d+s < d+t+1),
    hrows.2.1,hrows.2.2,if_neg h₁,if_neg h₂,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add hopt hr'),eq,sf_ot (isOT_add (vOpt_ot hg hL) ol)]
  exact add_lt_add_left _ hle


#print axioms extra_bump
#print axioms strict_weight
#print axioms not_bump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

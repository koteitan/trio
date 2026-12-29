import Inverse.VaultReturnChainZero

/-! # Common induction steps for an iterated return

Apply the smaller calls to the transported children. For subscripts
only new inputs to a bump can remain. For outputs only a new counted
child or an argument crossing the old step can remain.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut.Chain
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
    {A B : List Nat}

theorem blocks_eq (g : Chain M d j t) (hd : d ≤ x) (hl : x < d+t) (ρ : Valn) :
    blocks (M.take (j+t)) ρ (shk d (j-d) x) =
      blocks (M.take (d+t)) (pullback d (j-d) ρ) x := by
  have := g.before
  unfold blocks
  rw [g.kids hd hl,List.filter_map,List.map_map]
  have eq : (children (M.take (d+t)) x).filter
      ((fun c => decide (col (M.take (j+t)) c = bump (M.take (j+t)) (shk d (j-d) x))) ∘ shk d (j-d)) =
      (children (M.take (d+t)) x).filter (fun c => decide (col (M.take (d+t)) c = bump (M.take (d+t)) x)) := by
    apply List.filter_congr
    intro c hm
    obtain ⟨hxc,hc⟩ := mem_children hm
    rw [List.length_take] at hc
    have hx' : shk d (j-d) x < j+t := by rw [shk,if_pos hd];omega
    have hc' : shk d (j-d) c < j+t := by rw [shk,if_pos (by omega)];omega
    simp only [Function.comp_apply,col_take M hc',bump_take M hx',
      col_take M (by omega : c < d+t),bump_take M hl,g.raised hd hl (by omega : d ≤ c) (by omega)]
  rw [eq]
  apply List.map_congr_left
  intro c hm
  obtain ⟨hxc,hc⟩ := mem_children (List.mem_filter.mp hm).1
  rw [List.length_take] at hc
  simp only [Function.comp_apply,g.kids (by omega : d ≤ c) (by omega),List.map_map]
  rfl

theorem inserted (g : Chain M d j t) (hd : d ≤ x) (hc : c ∈ children M x) (hcu : c < d+t) :
    shk d (j-d) c ∈ children M (shk d (j-d) x) ∧ shk d (j-d) c < j+t := by
  have hc' : c ∈ children (M.take (d+t)) x := by
    rw [children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true hcu⟩
  have hm : shk d (j-d) c ∈ children (M.take (j+t)) (shk d (j-d) x) := by
    rw [g.kids hd ((mem_children hc).1.trans hcu)]
    exact List.mem_map_of_mem hc'
  rw [children_take,List.mem_filter] at hm
  exact ⟨hm.1,of_decide_eq_true hm.2⟩

theorem weights (hv : Prior M) (g : Chain M d j t) (hst : s < t)
    (hn : ¬ New M (j+s) (j+t)) (hpieces : Pieces (blocks M (valuation M) (j+s)))
    (ih : ∀ c ∈ children M (j+s), col M c = bump M (j+s) → ∀ k ∈ children M c,
      ∀ a, d+s < a → a < d+t → k = a+(j-d) →
      (valuation M).o k ≤ (valuation (M.take (d+t+1))).o a) :
    bumpW M (valuation M) (j+s) ≤ bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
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
  have h := bumpW_prefix_le_full (N:=M.take (d+t+1)) (τ:=ρ)
    (σ:=valuation (M.take (d+t+1))) (by omega : d+s < d+t)
    (fun c hc l b k hk l' => (step c hc l b k hk l').1)
    (fun c hc l b k hk l' => (step c hc l b k hk l').2)
    (fun _ _ _ _ hk => hp.ot_o _ (mem_children hk).2)
  rw [old] at h
  exact h.1

theorem positive (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Chain M d j t)
    (hst : s < t) (hr : rk false (j+s) < rk true n)
    (h₁ : entry M 1 (j+s) ≠ 0) (h₂ : entry M 2 (j+s) ≠ 0)
    (hn : ¬ New M (j+s) (j+t))
    (ih : ∀ r, s < r → r < t → rk true (j+r) < rk false (j+s) →
      (valuation M).o (j+r) ≤ (valuation (M.take (d+t+1))).o (d+r)) :
    (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) := by
  have hl := g.size
  have hdj := g.before
  have hM : j+s < M.length := by omega
  have hk := ((h.rank _ hM).2.2 h₁).2.2 h₂
  have hp : Pieces (blocks M (valuation M) (j+s)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((hk c hc hb k hm).trans hr),o_psi_form h.cons (mem_children hm).2⟩)
  have hle := weights hv g hst hn hp (by
    intro c hc hb k hm a hsa hat heq
    have ht := hk c hc hb k hm
    rw [show k = j+(a-d) by omega] at ht ⊢
    have hi := ih (a-d) (by omega) (by omega) ht
    rwa [show d+(a-d) = a by omega] at hi)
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
  rw [(h.cons _ hM).2,(hc _ hL).2,vRhs,vRhs,
    entry_take M 1 (by omega : d+s < d+t+1),entry_take M 2 (by omega : d+s < d+t+1),
    hrows.2.1,hrows.2.2,if_neg h₁,if_neg h₂,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add hopt hr'),eq,sf_ot (isOT_add (vOpt_ot hg hL) ol)]
  exact add_le_add_left _ hle

theorem sub (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Chain M d j t)
    (hst : s < t) (hr : rk false (j+s) < rk true n)
    (prev : Before M p rk (rk false (j+s))) (ih : Inside M d j t rk (rk false (j+s)))
    (extra : entry M 1 (j+s) ≠ 0 → entry M 2 (j+s) = 1 →
      New M (j+s) (j+t) →
      (valuation (M.take (j+t))).v (j+s) < (valuation M).v (j+s) →
      Paid M d j t false s) : Paid M d j t false s := by
  have hl := g.size
  have X := (sInvXJ_std H.std.1 H.std.2).1
  by_cases hz : entry M 1 (j+s) = 0
  · change (valuation M).v (j+s) ≤ _
    rw [(h.cons _ (by omega : j+s < M.length)).2,vRhs,if_pos hz]
    exact z_le _
  by_cases h₂ : entry M 2 (j+s) = 0
  · exact zero H hv h g hst hr prev h₂ (fun hst _ hlt => ih false _ hst hlt)
  by_cases hn : New M (j+s) (j+t)
  · rcases lt_or_ge ((valuation (M.take (j+t))).v (j+s)) ((valuation M).v (j+s)) with hg|hg
    · exact extra hz (by have := X.z2 (j+s);omega) hn hg
    exact hg.trans (g.sync.baseline H.std hv g.before hl hst).2
  exact positive H hv h g hst hr hz h₂ hn (fun r _ hst hr => ih true r hst hr)

theorem align_kids (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hst : s < t) (he : CL (M.take (d+t)) (d+s) = A ++ [c]) :
    ∃ L R : List Nat,
      CL (M.take (d+t+1)) (d+s) = A ++ c::L ∧
      CL M (j+s) = A.map (shk d (j-d)) ++ shk d (j-d) c::R ∧
      A.map (valuation (M.take (d+t+1))).o =
        (A.map (shk d (j-d))).map (valuation M).o ∧
      (valuation (M.take (d+t+1))).v (d+s) = (valuation M).v (j+s) := by
  have hl := g.size
  have hlt := g.before
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) := by
    rw [List.take_take,min_eq_left (by omega)]
  have H : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  have hleft := extend_step H (by rwa [ht] : CL ((M.take (d+t+1)).take (d+t)) (d+s) = A ++ [c])
  rw [ht] at hleft
  obtain ⟨L,hL,eL,vL⟩ := hleft
  have hp := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,
    he,List.map_append,List.map_singleton] at hp
  obtain ⟨R,hR,eR,vR⟩ := extend hs hv hl.le hp
  refine ⟨L,R,hL,hR,?_,vL.trans (((g.sync t le_rfl s hst).2).trans vR.symm)⟩
  rw [eL,eR,List.map_map]
  apply List.map_congr_left
  intro a ha
  have hm := mem_children (cl_mem_children (show a ∈ CL (M.take (d+t)) (d+s) by simp [he,ha]))
  obtain ⟨hl',ha'⟩ := hm
  rw [List.length_take] at ha'
  have h := (g.sync t le_rfl (a-d) (by omega)).1
  rw [show d+(a-d) = a by omega, show j+(a-d) = shk d (j-d) a by
    rw [shk,if_pos (by omega)];omega] at h
  exact h

theorem from_children (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Chain M d j t)
    (hst : s < t) (ih : Inside M d j t rk (rk true (j+s)))
    (hl : Row (Divergence.kids (M.take (d+t+1)) (d+s))) (hr : Row (Divergence.kids M (j+s))) (v : T) :
    Divergence.Ordered v (Divergence.kids (M.take (d+t+1)) (d+s)) (Divergence.kids M (j+s)) ∨
      Need v (CL (M.take (j+t)) (j+s)).length (Divergence.kids (M.take (d+t+1)) (d+s)) (Divergence.kids M (j+s)) := by
  have hlen := g.size
  have hdj := g.before
  have hsync := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hsync
  rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with hem|⟨A,c,he⟩
  · rw [hsync,hem,List.map_nil]
    cases hh : Divergence.kids M (j+s) with
    | nil => exact .inl (.inl ⟨_,rfl⟩)
    | cons a l => exact .inr (.fresh [] _ l a rfl rfl rfl)
  obtain ⟨L,R,hL,hR,eq,_⟩ := align_kids H.std hv g hst he
  have hm := mem_children (cl_mem_children (show c ∈ CL (M.take (d+t)) (d+s) by simp [he]))
  obtain ⟨hxc,hc⟩ := hm
  rw [List.length_take] at hc
  have hmc : shk d (j-d) c ∈ CL M (j+s) := by simp [hR]
  have hh : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hmc).2
  have hlt := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hmc) hh.1 hh.2
  have hcol : j+(c-d) = shk d (j-d) c := by rw [shk,if_pos (by omega)];omega
  have hle : (valuation M).o (shk d (j-d) c) ≤ (valuation (M.take (d+t+1))).o c := by
    have hh' := ih true (c-d) (by omega) (by rw [hcol];exact hlt)
    simp only [Paid,if_true] at hh'
    rw [hcol,show d+(c-d) = c by omega] at hh'
    exact hh'
  rw [hsync,List.length_map,he,List.length_append,List.length_singleton,
      show A.length = (A.map (valuation (M.take (d+t+1))).o).length by simp]
  refine last_common (l:=L.map (valuation (M.take (d+t+1))).o) (r:=R.map (valuation M).o) hl hr ?_ ?_ hle
  · unfold Divergence.kids
    rw [hL,List.map_append,List.map_cons]
  · unfold Divergence.kids
    rw [hR,List.map_append,List.map_cons,eq]

theorem out (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (g : Chain M d j t) (hst : s < t) (hr : rk true (j+s) < rk true n)
    (ih : Inside M d j t rk (rk true (j+s)))
    (extra : (valuation (M.take (j+t))).o (j+s) < (valuation M).o (j+s) →
      (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
      Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
        (Divergence.kids (M.take (d+t+1)) (d+s)) (Divergence.kids M (j+s)) →
      Paid M d j t true s) : Paid M d j t true s := by
  have hl := g.size
  have hdj := g.before
  have hlr : j+s < M.length := by omega
  have hll : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  rcases lt_or_ge ((valuation (M.take (j+t))).o (j+s)) ((valuation M).o (j+s)) with hu|hu
  case inr => exact hu.trans (g.sync.baseline H.std hv g.before hl hst).1
  have hsub : (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) :=
    ih false s hst (h.rank _ hlr).1
  obtain ⟨he,ho⟩ := output h hh hlr hr
  have hleft : Row (Divergence.kids (M.take (d+t+1)) (d+s)) := cl_vals hc hg hll
  have hright : Row (Divergence.kids M (j+s)) := by
    refine ⟨?_,hh _ hlr hr⟩
    intro x hx
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hx
    exact ho _ hm
  change (valuation M).o (j+s) ≤ (valuation (M.take (d+t+1))).o (d+s)
  rcases lt_or_eq_of_le hsub with hlt|heq
  · rw [he,o_cl_eq hc hg hll]
    exact (psi_lt_psi_z_iff.mpr (.inl hlt)).le
  rcases from_children H hv h g hst ih hleft hright ((valuation M).v (j+s)) with ok|need
  · rw [he,o_cl_eq hc hg hll,← heq]
    exact psi_le_psi_arg (ordered_le hleft hright ok)
  exact extra hu heq need


#print axioms sub
#print axioms out
end Ytosk.Inverse.Extension.Walk.Ranked.Cut.Chain

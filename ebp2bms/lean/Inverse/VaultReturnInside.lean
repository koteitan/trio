import Inverse.VaultReturnJump

/-! # Internal calls of the two equal prefixes

Under a bump, changes to the outputs of existing grandchildren can
be handled one at a time. The two calls only need a separate comparison
if the right extension brings in a new bump or a new grandchild.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M N : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
    {ρ τ : Valn}

/-- At y a new input to the weight occurs outside the common part. -/
def New (M : Mat) (y u : Nat) :=
  ∃ c ∈ children M y, col M c = bump M y ∧
    (u ≤ c ∨ ∃ k ∈ children M c, u ≤ k)

theorem unchanged (hn : ¬ New M y u) (hy : y < u) (ρ : Valn) :
    blocks M ρ y = blocks (M.take u) ρ y := by
  have hc : (children M y).filter (fun c => decide (col M c = bump M y)) =
      (children (M.take u) y).filter (fun c => decide (col (M.take u) c = bump (M.take u) y)) := by
    rw [children_take,List.filter_filter]
    apply List.filter_congr
    intro c hm
    by_cases hcu : c < u
    · simp [hcu,col_take _ hcu,bump_take _ hy]
    have he : col M c ≠ bump M y := fun he => hn ⟨_,hm,he,.inl (by omega)⟩
    simp [he,hcu]
  unfold blocks
  rw [← hc]
  apply List.map_congr_left
  intro c hm
  obtain ⟨hmem,hb⟩ := List.mem_filter.mp hm
  rw [children_take,List.filter_eq_self.mpr]
  intro k hk
  exact decide_eq_true (lt_of_not_ge (fun h => hn ⟨_,hmem,of_decide_eq_true hb,.inr ⟨k,hk,h⟩⟩))

def pullback (d q : Nat) (ρ : Valn) : Valn := ⟨ρ.o ∘ shk d q,ρ.v ∘ shk d q⟩

theorem insert_blocks (ins : Insert M N d q) (hd : d ≤ x) (hl : x < M.length) (ρ : Valn) :
    blocks N ρ (shk d q x) = blocks M (pullback d q ρ) x := by
  unfold blocks
  rw [ins.kids hd,List.filter_map,List.map_map]
  have eq : (children M x).filter ((fun c => decide (col N c = bump N (shk d q x))) ∘ shk d q) =
      (children M x).filter (fun c => decide (col M c = bump M x)) := by
    apply List.filter_congr
    intro c hm
    simp only [Function.comp_apply,ins.cols _ (mem_children hm).2,ins.raised hl]
  rw [eq]
  apply List.map_congr_left
  intro c hm
  have hc := (mem_children (List.mem_filter.mp hm).1).1
  simp only [Function.comp_apply,ins.kids (show d ≤ c by omega),List.map_map]
  rfl

theorem read_opt (hs : standard M) (hv : Prior M) (hu : u ≤ M.length) (hy : y < u) :
    vOpt (valuation (M.take u)) (par (M.take u) 1 y) = vOpt (valuation M) (par M 1 y) := by
  rw [par_take _ _ _ hy]
  cases he : par M 1 y with
  | none => rfl
  | some b =>
    exact read_prefix hs hv hy (par_lt _ _ _ _ he) hu (.inl (by rw [par_take _ _ _ hy,he]))

theorem parents (hs : standard M) (hv : Prior M) (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (hst : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) =
      vOpt (valuation (M.take (d+t+1))) (par (M.take (d+t+1)) 1 (d+s)) := by
  have hl := g.size
  have hdj := g.before
  rw [read_opt hs hv (by omega) (by omega),← read_opt hs hv hl.le (by omega : j+s < j+t),
    ← read_opt hs hv (by omega : d+t ≤ M.length) (by omega : d+s < d+t)]
  have ins := g.insert hd hj (by omega)
  have h := ins.weak (by rw [List.length_take];omega : d+s < (M.take (d+t)).length)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at h
  rw [h]
  cases he : par (M.take (d+t)) 1 (d+s) with
  | none => rfl
  | some b =>
    have hb := par_lt _ _ _ _ he
    change (valuation (M.take (j+t))).v (shk d (j-d) b) = (valuation (M.take (d+t))).v b
    by_cases hdb : d ≤ b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hdb
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos (by omega)];omega]
      exact (synced hs hv hd hj g t le_rfl r (by omega)).2.symm
    have hh := ins.weak (by rw [List.length_take];omega : d+s < (M.take (d+t)).length)
    rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,
      he,Option.map_some,shk,if_neg hdb] at hh
    rw [shk,if_neg hdb]
    exact (read_prefix hs hv (by omega) (by omega) hl.le (.inl hh)).trans
      (read_prefix hs hv (by omega) hb (by omega) (.inl he)).symm

theorem inserted (ins : Insert (M.take u) (M.take t) d q)
    (hd : d ≤ x) (hc : c ∈ children M x) (hcu : c < u) :
    shk d q c ∈ children M (shk d q x) ∧ shk d q c < t := by
  have hc' : c ∈ children (M.take u) x := by
    rw [children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true hcu⟩
  have hm : shk d q c ∈ children (M.take t) (shk d q x) := by
    rw [ins.kids hd]
    exact List.mem_map_of_mem hc'
  rw [children_take,List.mem_filter] at hm
  exact ⟨hm.1,of_decide_eq_true hm.2⟩

theorem weights (hv : Prior M) (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (hst : s < t)
    (hn : ¬ New M (j+s) (j+t)) (hpieces : Pieces (blocks M (valuation M) (j+s)))
    (ih : ∀ c ∈ children M (j+s), col M c = bump M (j+s) → ∀ k ∈ children M c,
      ∀ a, d+s < a → a < d+t → k = a+(j-d) →
      (valuation M).o k ≤ (valuation (M.take (d+t+1))).o a) :
    bumpW M (valuation M) (j+s) ≤ bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
  have hdj := g.before
  have hl := g.size
  have ins := g.insert hd hj (by omega)
  have hlx : d+s < (M.take (d+t)).length := by rw [List.length_take];omega
  have heq : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  have hblocks := insert_blocks ins (by omega : d ≤ d+s) hlx (valuation M)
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
    have hdc := inserted ins (by omega : d ≤ d+s) hc.1 hc'
    have hdk := inserted ins (by omega : d ≤ c) hk.1 hk'
    rw [heq] at hdc
    have hcol := ins.cols _ (by rw [List.length_take];omega : c < (M.take (d+t)).length)
    have hbump := ins.raised hlx
    rw [col_take M hdc.2,col_take M hc'] at hcol
    rw [heq,bump_take M (by omega : j+s < j+t),bump_take M (by omega : d+s < d+t)] at hbump
    rw [col_take M (by omega : c < d+t+1),bump_take M (by omega : d+s < d+t+1)] at hb
    have hbc := hcol.trans (hb.trans hbump.symm)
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
    (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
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
  have hle := weights hv g hd hj hst hn hp (by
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
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at hrows
  have hr' : isOT (bumpW M (valuation M) (j+s)) = true := by rw [bump_weight hp];exact hp.ot
  have pr : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o hc hg (mem_children hm).2)
  have ol : isOT (bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) = true := by
    rw [bump_weight pr]
    exact pr.ot
  unfold bumpW at hr' ol
  have hopt := opt h hM hr
  have eq := parents H.std hv g hd hj hst
  rw [(h.cons _ hM).2,(hc _ hL).2,vRhs,vRhs,
    entry_take M 1 (by omega : d+s < d+t+1),entry_take M 2 (by omega : d+s < d+t+1),
    hrows.2.1,hrows.2.2,if_neg h₁,if_neg h₂,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add hopt hr'),eq,sf_ot (isOT_add (vOpt_ot hg hL) ol)]
  exact add_le_add_left _ hle

/-- A single bound on each earlier call in the equal part of the
two suffixes. true selects the output, false the subscript. -/
def Paid (M : Mat) (d j t : Nat) (out : Bool) (s : Nat) :=
  let call := if out then Valn.o else Valn.v
  call (valuation M) (j+s) ≤ call (valuation (M.take (d+t+1))) (d+s)

def Inside (M : Mat) (d j t : Nat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ out s, s < t → rk out (j+s) < r → Paid M d j t out s

theorem sub (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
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
  · exact zero H hv h g hd hj hst hr prev h₂ (fun hst _ hlt => ih false _ hst hlt)
  by_cases hn : New M (j+s) (j+t)
  · rcases lt_or_ge ((valuation (M.take (j+t))).v (j+s)) ((valuation M).v (j+s)) with hg|hg
    · exact extra hz (by have := X.z2 (j+s);omega) hn hg
    exact hg.trans ((synced H.std hv hd hj g).baseline H.std hv g.before hl hst).2
  exact positive H hv h g hd hj hst hr hz h₂ hn (fun r _ hst hr => ih true r hst hr)

#print axioms parents
#print axioms weights
#print axioms positive
#print axioms sub
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

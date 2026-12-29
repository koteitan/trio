import Inverse.VaultReturnChainGuard

/-! # Pulling a candidate upgrade back one immediate return

The depth threshold is a parameter. It may come from a difference
several returns earlier, instead of the next column of this pair.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Candidate (M : Mat) (y b q : Nat) : Prop where
  mid : entry M 1 y ≠ 0
  zero : entry M 2 y = 0
  shape : ∃ m, par M 1 y = some m ∧ par M 1 b = some m ∧
    col M b = (entry M 0 m + 1,entry M 1 y,entry M 2 m + 1)
  above : Anc0 M b y
  earlier : b < y
  depth : entry M 0 b < q

theorem Hop.pull (g : Hop M d j t) (hs : standard M)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hd : entry M 0 d < q)
    (h : Candidate M y b (q + (entry M 0 j - entry M 0 d))) :
    ∃ a, shk d (j-d) a = b ∧ Candidate M x a q := by
  have f := g.step
  have hi := f.zero
  have hj := f.bottom
  have hdj := g.before
  have ht := g.pos
  have hl := g.size
  obtain ⟨h₁,h₂,⟨m,hp,hq,he⟩,ha,hb,hn⟩ := h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ y by omega)
  obtain rfl : x = d+v := by omega
  have tr := g.lift
  have hp₀ := g.weak hs (by omega : v < t)
  rw [par_take M 1 _ (by omega),hp,par_take M 1 _ (by omega)] at hp₀
  have hmb := par_lt _ _ _ _ hq
  have hby := anc0_of_take (tr.left.tree v (by omega))
  have hm := e0_of_col he
  have hpar := par0_of_upgshape hq hm
  have h₁' := (g.same v (by omega)).2.1.trans_ne h₁
  have h₂' := (g.same v (by omega)).2.2.trans h₂
  have hne : j ≠ b := by
    intro h'
    have := e2_of_col he
    subst b
    omega
  by_cases hext : b < j
  · have hmi := f.weak hby hp (by omega)
    have hbi : b < d := by
      have := anc0_e0_lt (f.path) hdj.ne
      have := anc0_e0_lt (earlier_path (f.path.trans hby) (anc0_of_par M 1 _ _ hp) hmi.le) hmi.ne
      by_contra! hh
      have hl' := earlier_path hby ha hext.le
      have hdb := earlier_path hl' f.path hh
      have hne' : d ≠ b := by intro e;have := e2_of_col he;subst b;omega
      have := anc0_e0_lt hdb hne'
      omega
    have hax := earlier_path (f.path.trans hby) ha hbi.le
    have hp' : par M 1 (d+v) = some m := by
      apply (option_map_inj (shk_inj d (j-d))).mp
      rw [← hp₀,shk,if_neg (by omega)]
    have := anc0_e0_lt hax hbi.ne
    rw [← (g.same v (by omega)).2.1] at he
    exact ⟨b,by rw [shk,if_neg (by omega)],h₁',h₂',⟨_,hp',hq,he⟩,
      (hax.trans (anc0_of_take (tr.right.tree v (by omega)))),(by omega),(by omega)⟩
  have hmb' := (anc0_par (earlier_path ha hby (by omega)) hne hpar).le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ b by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hmb'
  have shift (a) : shk d (j-d) (d+a) = j+a := by rw [shk,if_pos (by omega)];omega
  have parent {a} (ha : a < t) (hp : par M 1 (j+a) = some (j+u)) :
      par M 1 (d+a) = some (d+u) := by
    have hq' := g.weak hs ha
    rw [par_take M 1 _ (by omega),hp,par_take M 1 _ (by omega)] at hq'
    apply (option_map_inj (shk_inj d (j-d))).mp
    rw [← hq',shift]
  have he' : col M (d+r) = (entry M 0 (d+u)+1,entry M 1 (d+v),entry M 2 (d+u)+1) := by
    rw [col_eq_entries] at he ⊢
    have := g.same r (by omega)
    have := g.same u (by omega)
    have := g.same v (by omega)
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨by omega,by omega,by omega⟩
  have ha' : Anc0 (M.take (j+t)) (j+r) (j+v) :=
    (anc0_congr_le (B:=j+v) (fun _ h => par_take M 0 _ (by omega : _ < j+t)) le_rfl).mpr ha
  have := (g.same u (by omega)).1
  have := anc0_e0_lt f.path hdj.ne
  have := (g.same r (by omega)).1
  exact ⟨d+r,shift r,h₁',h₂',⟨_,(parent (by omega) hp), (parent (by omega) hq),he'⟩,
    (anc0_of_take (tr.ancestor (by omega) ha')),(by omega),(by omega)⟩


theorem still_open (hs : standard M) (hu : u ≤ t) (hb : b < u)
    (hn : topped (M.take u) b ≠ true) : topped (M.take t) b ≠ true := by
  intro hp
  apply hn
  unfold topped
  cases hh : (children (M.take u) b).getLast? with
  | none => rfl
  | some c =>
    have hm := List.mem_of_getLast? hh
    rw [children_take,List.mem_filter] at hm
    have hc' : c < u := of_decide_eq_true hm.2
    have hc'' : c ∈ children (M.take t) b := by
      rw [children_take,List.mem_filter]
      exact ⟨hm.1,decide_eq_true (by omega)⟩
    have he := bump_of_topped (Sibling.take hs) hc'' hp
    rw [col_take M (by omega : c < t),bump_take M (by omega : b < t)] at he
    apply decide_eq_true
    rw [col_take M hc',bump_take M hb,he]

theorem Hop.carry (g : Hop M d j t) (hs : standard M) (hv : Prior M)
    (hab : shk d (j-d) a = b) (ha : a < d+t) (hn : topped (M.take (d+t)) a ≠ true) :
    (valuation M).v a = (valuation M).v b ∧ topped (M.take (j+t)) b ≠ true := by
  have := g.before
  have := g.size
  by_cases hda : d ≤ a
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hda
    rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hda];omega] at hab
    subst b
    have htop := g.lift.top (a:=r) (by omega)
    have hn' : topped (M.take (j+t)) (j+r) ≠ true := by rwa [htop]
    refine ⟨?_,hn'⟩
    rw [← frozen hs hv (by omega : d+r < d+t) (by omega) hn,
      ← frozen hs hv (by omega : j+r < j+t) g.size hn']
    exact (g.step.synced hs hv g.size g.same t le_rfl r (by omega)).2
  rw [shk,if_neg hda] at hab
  subst b
  exact ⟨rfl,still_open hs (by omega) ha hn⟩

#print axioms Hop.pull
#print axioms Hop.carry
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

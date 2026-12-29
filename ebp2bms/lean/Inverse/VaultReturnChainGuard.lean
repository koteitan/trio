import Inverse.VaultReturnChainLift

/-! # Transport of strict middle ancestors along a chain

An ancestor outside the newest pair may still be inside an earlier pair.
Compose the individual index maps and retain its middle entry and value.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Hop (M : Mat) (d j t : Nat) : Prop where
  step : Immediate M d j
  pos : 0 < t
  size : j+t ≤ M.length
  same : Aligned M d j t

namespace Hop
variable (g : Hop M d j t)
include g

theorem before : d < j := (mem_children g.step.child).1

theorem lift : Lift (M.take (j+t)) (M.take (d+t)) j d t := by
  have hi := g.step.zero
  have hj := g.step.bottom
  have hdj := g.before
  have ht := g.pos
  have hl := g.size
  have h := g.step.deep_left hdj g.same
  refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hj],?_⟩,
    ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,?_,?_,?_⟩
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx.le
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    have := (g.same u (by omega)).1
    have := h (d+u) (by omega) (by omega)
    omega
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact h x hx (by omega)
  · intro a ha
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact (g.same a ha).1.symm
  · intro a ha
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    exact (g.same a ha).2.1.symm
  · intro a ha
    rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact (g.same a ha).2.2.symm

theorem weak (hs : standard M) (hst : s < t) :
    par (M.take (j+t)) 1 (j+s) =
      (par (M.take (d+t)) 1 (d+s)).map (shk d (j-d)) := by
  have := g.size
  have := g.before
  have tr := g.lift
  have ft := g.step.take (by have := g.pos;omega : j < j+t)
  have top : (M.take (j+t)).take (d+t) = M.take (d+t) := by rw [List.take_take,min_eq_left (by omega)]
  have tr' : Lift (M.take (j+t)) ((M.take (j+t)).take (d+t)) j d t := by rwa [top]
  have outer (x) (hx : x < d) := Immediate.external_parents tr' ft g.before (Sibling.take hs) hst hx
  simp only [top] at outer
  cases hp : par (M.take (d+t)) 1 (d+s) with
  | some b =>
    rw [Option.map_some]
    by_cases hl : b < d
    · rw [shk,if_neg (by omega)]
      exact (outer b hl).mpr hp
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos (by omega)];omega]
    exact tr.flip.weak hst hp
  | none =>
    cases hq : par (M.take (j+t)) 1 (j+s) with
    | none => rfl
    | some b =>
      suffices ∃ c, par (M.take (d+t)) 1 (d+s) = some c by simp [hp] at this
      by_cases hl : b < j
      · exact ⟨_,(outer b (ft.weak (tr.left.tree s hst) hq hl)).mp hq⟩
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
      exact ⟨_,tr.weak hst hq⟩

theorem parents (hs : standard M) (hv : Prior M) (hst : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) =
      vOpt (valuation M) (par M 1 (d+s)) := by
  have hl := g.size
  have hdj := g.before
  rw [← read_opt hs hv hl (by omega : j+s < j+t),
    ← read_opt hs hv (by omega : d+t ≤ M.length) (by omega : d+s < d+t)]
  rw [g.weak hs hst]
  cases he : par (M.take (d+t)) 1 (d+s) with
  | none => rfl
  | some b =>
    have hb := par_lt _ _ _ _ he
    change (valuation (M.take (j+t))).v (shk d (j-d) b) = (valuation (M.take (d+t))).v b
    by_cases hdb : d ≤ b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hdb
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos (by omega)];omega]
      exact (g.step.synced hs hv g.size g.same t le_rfl r (by omega)).2.symm
    have hh := g.weak hs hst
    rw [he,Option.map_some,shk,if_neg hdb] at hh
    rw [shk,if_neg hdb]
    exact (read_prefix hs hv (by omega) (by omega) hl (.inl hh)).trans
      (read_prefix hs hv (by omega) hb (by omega) (.inl he)).symm


theorem guard (hs : standard M) (hv : Prior M)
    (hst : s < t) (hg : TRIO.le1 M m (d+s)) (hm : m < d+s) :
    TRIO.le1 M (shk d (j-d) m) (j+s) ∧
    entry M 1 (shk d (j-d) m) = entry M 1 m ∧
    (valuation M).v (shk d (j-d) m) = (valuation M).v m := by
  have := g.before
  have := g.size
  induction s using Nat.strong_induction_on with
  | h s ih =>
    obtain ⟨b,hp,hmb⟩ := le1_par1_down hg hm.ne'
    have hb := par_lt _ _ _ _ hp
    have hq := g.weak hs hst
    rw [par_take M 1 _ (by omega),par_take M 1 _ (by omega),hp,Option.map_some] at hq
    have above := middle_ancestor hmb
    have hmb' := above.le
    by_cases hd : d ≤ b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hd];omega] at hq
      rcases lt_or_eq_of_le hmb' with hlt|he
      · obtain ⟨hm',he,hv'⟩ := ih r (by omega) (by omega) hmb hlt
        exact ⟨le1_par1_up hm' hq (by omega),he,hv'⟩
      subst m
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hd];omega]
      refine ⟨le1_par1_up (le1_self (by omega)) hq (by omega),
        (g.same r (by omega)).2.1.symm,?_⟩
      have hl := read_prefix hs hv (by omega : d+s < d+t) hb (by omega)
        (.inl (by rw [par_take M 1 _ (by omega),hp]))
      have hr := read_prefix hs hv (by omega : j+s < j+t) (by omega : j+r < j+s) (by omega)
        (.inl (by rw [par_take M 1 _ (by omega),hq]))
      exact hr.symm.trans ((g.step.synced hs hv g.size g.same t le_rfl r (by omega)).2.symm.trans hl)
    rw [shk,if_neg hd] at hq
    rw [shk,if_neg (by omega)]
    exact ⟨le1_par1_up hmb hq (by omega),rfl,rfl⟩


end Hop

theorem Route.parents (hs : standard M) (hv : Prior M) (g : Route M d j t)
    (ha : a < t) : vOpt (valuation M) (par M 1 (j+a)) =
      vOpt (valuation M) (par M 1 (d+a)) := by
  induction g generalizing a with
  | base gap =>
    have := gap.before
    have := gap.size
    rw [gap.parents hs hv ha,read_opt hs hv (by omega) (by omega)]
  | direct f gap => exact Hop.parents ⟨f,gap.pos,gap.size.le,gap.same⟩ hs hv ha
  | @more d j t s k u old gap next pos len size same ih =>
    have h : Hop M (j+s) k u := ⟨next,pos,size,same⟩
    have h' := ih (a:=s+a) (by omega)
    simp only [← Nat.add_assoc] at h'
    exact (h.parents hs hv ha).trans h'

theorem Chain.parents (g : Chain M d j t) (hs : standard M) (hv : Prior M) (hst : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) =
      vOpt (valuation (M.take (d+t+1))) (par (M.take (d+t+1)) 1 (d+s)) := by
  have := g.before
  have := g.size
  rw [read_opt hs hv (by omega) (by omega),g.route.parents hs hv hst]

theorem Route.guard (g : Route M d j t) (hs : standard M) (hv : Prior M)
    (ha : a < t) (hg : TRIO.le1 M m (d+a)) (hm : m < d+a) :
    ∃ b, TRIO.le1 M b (j+a) ∧ entry M 1 b = entry M 1 m ∧
      (valuation M).v b = (valuation M).v m := by
  induction g generalizing a with
  | base gap => exact ⟨_,gap.guard hs hv ha hg hm⟩
  | direct f gap => exact ⟨_,Hop.guard ⟨f,gap.pos,gap.size.le,gap.same⟩ hs hv ha hg hm⟩
  | @more d j t s k u old gap next pos len size same ih =>
    have h : Hop M (j+s) k u := ⟨next,pos,size,same⟩
    rw [Nat.add_assoc] at hg hm
    obtain ⟨b,hb,eb,vb⟩ := ih (a:=s+a) (by omega) hg hm
    have lt := (le1_window hg.2.1 (middle_ancestor hg)).mp hg _ (middle_ancestor hg)
      (.refl _) hm.ne'
    have he := (gap.same (s+a) (by omega)).2.1
    have hlt := (middle_ancestor hb).le.lt_of_ne (by intro eq;rw [eq] at eb;omega)
    rw [← Nat.add_assoc] at hlt hb
    obtain ⟨hc,ec,vc⟩ := h.guard hs hv ha hb hlt
    exact ⟨_,hc,ec.trans eb,vc.trans vb⟩

theorem Chain.guard (g : Chain M d j t) (hs : standard M) (hv : Prior M)
    (ha : a < t) (hg : TRIO.le1 M m (d+a)) (hm : m < d+a) :
    ∃ b, TRIO.le1 M b (j+a) ∧ entry M 1 b = entry M 1 m ∧
      (valuation M).v b = (valuation M).v m := g.route.guard hs hv ha hg hm

#print axioms Chain.parents
#print axioms Chain.guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

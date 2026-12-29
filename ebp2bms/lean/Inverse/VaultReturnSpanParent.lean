import Inverse.VaultReturnSpanGuard

/-! # Pull a middle parent back through the unshifted part of a matched branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem middle_link (f : TRIO.le1 M x i) (g : TRIO.le1 M i j) : TRIO.le1 M x j := by
  have a := row_one f
  have b := row_one g
  apply (le1_window g.2.1 (a.trans b)).mpr
  intro k hk h ne
  rcases anc0_total h b with left|right
  · exact (le1_window f.2.1 a).mp f _ hk left ne
  by_cases e : k = i
  · subst k;exact (le1_window f.2.1 a).mp f _ hk (.refl _) ne
  have lt := (le1_window g.2.1 b).mp g _ right h e
  by_cases eq : i = x
  · rwa [eq] at lt
  exact ((le1_window f.2.1 a).mp f _ a (.refl _) eq).trans lt

theorem HeartMatch.low_middle (f : HeartMatch M x a r u) (hl : j < u)
    (xl : x+u ≤ M.length) (al : a+u ≤ M.length) (low : ¬ TRIO.le1 M a (a+j)) :
    entry M 1 (a+j) = entry M 1 (x+j) := by
  rw [f.middle hl,if_neg (mt (f.guarded hl (by omega) (by omega)).mp low),Nat.add_zero]

theorem HeartMatch.pull_low_parent (hs : standard M) (f : HeartMatch M x a r u) (hl : j < u)
    (xl : x+u ≤ M.length) (al : a+u ≤ M.length) (low : ¬ TRIO.le1 M a (a+j))
    (hp : par M 1 (a+j) = some (a+m)) :
    par M 1 (x+j) = some (x+m) ∧ ¬ TRIO.le1 M a (a+m) := by
  have := par_lt _ _ _ _ hp
  have gd := le1_par1_up (le1_self (by omega)) hp (by omega)
  have ng : ¬ TRIO.le1 M a (a+m) := fun h => low (middle_link h gd)
  have mm := f.low_middle (by omega) xl al ng
  have mj := f.low_middle hl xl al low
  have pa := row_one gd
  have path := (f.ancestor hl.le (by omega : m ≤ j) (f.depth hl)).mpr pa
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
  refine ⟨par_of_window hs (by omega) ((le1_window (by omega) path).mpr ?_) (by omega),ng⟩
  intro k hk h ne
  have := hk.le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have := h.le
  have p := (f.ancestor hl.le (by omega : q ≤ j) (f.depth hl)).mp h
  have sub := anc_between pa (a+q) (by omega) p.le
  have lt := (le1_window gd.2.1 pa).mp gd _ sub p (by omega)
  have nq : ¬ TRIO.le1 M a (a+q) := by
    intro g
    have am := anc_between (row_one g) (a+m) (by omega) sub.le
    exact ng ((le1_window (by omega) am).mpr
      (fun _ hm hm' hn => (le1_window g.2.1 (row_one g)).mp g _ hm (hm'.trans sub) hn))
  have := f.low_middle (by omega) xl al nq
  omega

theorem branch_open {V U : T} (hs : standard M)
    (f : BranchMap (M.take (x+u)) (M.take (a+u)) x d V U) (eq : x+d = a)
    (xl : x+u ≤ M.length) (lt : 0 < j) (le : j < u)
    (top : entry M 2 (x+j) = 1) (op : topped (M.take (x+u)) (x+j) ≠ true) :
    topped (M.take (a+u)) (a+j) ≠ true := by
  have nn : CL (M.take (x+u)) (x+j) ≠ [] := fun nil =>
    op (empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),top]) nil)
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ nn
  have mem : k+d ∈ CL (M.take (a+u)) (a+j) := by
    rw [show a+j = x+j+d by omega,f.cl (x+j) (by omega) (by rw [List.length_take];omega)]
    exact List.mem_map_of_mem hk
  intro h
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1
    (bump_of_topped (Sibling.take hs) (cl_mem_children mem) h)


#print axioms HeartMatch.pull_low_parent
#print axioms branch_open
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

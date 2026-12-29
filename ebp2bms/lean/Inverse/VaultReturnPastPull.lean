import Inverse.VaultReturnPastBump

/-! # Recover middle parents throughout a matched heart -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem HeartMatch.pull_parent (hs : standard M) (f : HeartMatch M x a r u) (hl : j < u)
    (xl : x+u ≤ M.length) (al : a+u ≤ M.length)
    (hp : par M 1 (a+j) = some (a+m)) : par M 1 (x+j) = some (x+m) := by
  by_cases gd : TRIO.le1 M a (a+j)
  case neg => exact (f.pull_low_parent hs hl xl al gd hp).1
  have := par_lt _ _ _ _ hp
  obtain ⟨q,hq,gm⟩ := le1_par1_down gd (by omega)
  rw [hp] at hq
  cases hq
  have root := (f.guarded hl (by omega) (by omega)).mpr gd
  have sub := (f.guarded (by omega) (by omega) (by omega)).mpr gm
  have mid (k) (lt : k < u) (g : TRIO.le1 M x (x+k)) :
      entry M 1 (a+k) = entry M 1 (x+k) + r := by rw [f.middle lt,if_pos g]
  have := mid _ hl root
  have := mid _ (by omega) sub
  have rel := le1_par1_up (le1_self (by omega)) hp (by omega)
  have pa := row_one rel
  have path := (f.ancestor hl.le (by omega : m ≤ j) (f.depth hl)).mpr pa
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
  refine par_of_window hs (by omega) ((le1_window (by omega) path).mpr ?_) (by omega)
  intro k hk h ne
  have := hk.le
  have := h.le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have p := (f.ancestor hl.le (by omega : q ≤ j) (f.depth hl)).mp h
  have lt := (le1_window rel.2.1 pa).mp rel _ (anc_between pa _ (by omega) p.le) p (by omega)
  have g := (row_one sub).trans hk
  have := mid q (by omega) ((le1_window (by omega) g).mpr
    (fun _ s t ne => (le1_window root.2.1 (row_one root)).mp root _ s (t.trans h) ne))
  omega



theorem StableFrame.pull_forward (hs : standard M) (f : StableFrame M x b a r u m)
    (old : l+1 < u) (jump : upg M (a+l) = some (a+l+1)) :
    upg M (x+l) = some (x+l+1) ∧ TNB (M.take (x+u)) (x+l+1) := by
  have := f.len
  have := f.size
  have := f.gap.size
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨p,hp,hq,col',_⟩ := upg_spec jump
  have pc := par0_of_upgshape hq (e0_of_col col')
  have ap := anc0_par (anc_between f.target.path (a+l+1) (by omega) (by omega)) (by omega) pc
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ap.le
  have := par_lt _ _ _ _ hp
  have lp := f.gap.same.pull_parent hs (by omega) (by omega) (by omega) hp
  have lq := f.gap.same.pull_parent hs old (by omega) (by omega) hq
  have eq := T0H10Core.par1_row_eq_succ X.r1s lp
  have eq' := T0H10Core.par1_row_eq_succ X.r1s lq
  have pos := (upg_e12 jump).2
  have := X.z2 (a+l)
  have bot : entry M 2 (a+l) = entry M 2 (x+l) := e2_of_col (f.gap.same _ (by omega))
  have dep := f.gap.same.depth old
  have := f.gap.same.depth (by omega : t < u)
  have e : entry M 2 (a+(l+1)) = entry M 2 (x+(l+1)) := e2_of_col (f.gap.same _ old)
  have e' : entry M 2 (a+t) = entry M 2 (x+t) := e2_of_col (f.gap.same _ (by omega))
  simp only [← Nat.add_assoc] at lq eq' dep e
  constructor
  · unfold upg
    rw [if_neg (by omega),lp]
    refine if_pos ⟨lq,?_⟩
    rw [col_eq_entries] at col' ⊢
    simp only [Prod.mk.injEq] at col' ⊢
    omega
  have pc' := par0_of_upgshape lq (by have := X.r0p _ _ pc;omega)
  intro j hj bad
  rw [par_take _ _ _ (by omega),pc'] at hj
  cases hj
  rw [col_take _ (by omega),bump_take _ (by omega)] at bad
  have := bump_e1 bad
  omega

#print axioms StableFrame.pull_forward
#print axioms HeartMatch.pull_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

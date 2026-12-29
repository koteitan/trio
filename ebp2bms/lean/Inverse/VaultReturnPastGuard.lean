import Inverse.VaultReturnPastForce

/-! # Upgrades leaving a bottom-zero path can only use a parent at or below the original level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroAbove.shallow_parent (hs : standard M) (g : ZeroAbove M a i)
    (path : Anc0 M i j) (lim : entry M 0 k ≤ entry M 0 i) (jl : j < M.length)
    (jump : upg M j = some k) (hp : par M 1 j = some p) : p ≤ a := by
  have := path.le
  obtain ⟨c,pc,hk,col',cases⟩ := upg_spec jump
  rw [hp] at pc
  obtain rfl := Option.some.inj pc
  have pk := e0_of_col col'
  have pi : Anc0 M p i := by
    rcases anc0_total (anc0_of_par M 1 _ _ hp) path with on|back
    · exact on
    by_cases e : i = p
    · subst p; omega
    have := anc0_e0_lt back e
    omega
  have ne : p ≠ i := by intro e;subst p;omega
  by_contra! ap
  have gd := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans jl)) hp jl
  have guard := (le1_window (by have := pi.le;omega) pi).mpr
    (fun _ f h n => (le1_window jl (pi.trans path)).mp gd _ f (h.trans path) n)
  have hi := (le1_window g.guard.2.1 (row_one g.guard)).mp g.guard _ (anc_between
    (row_one g.guard) _ ap.le pi.le) pi ap.ne'
  obtain ⟨zero,below⟩ := g.all _ guard hi
  have ch : k ∈ children M p := mem_children_iff.mpr
    ⟨upg_lt jl jump,par0_of_upgshape hk pk⟩
  have := e2_of_col col'
  rcases cases with rfl|⟨past,_⟩
  · obtain ⟨d,child,h⟩ := child_toward pi ne (by omega)
    have low : ZeroChild M p d := ⟨child,zero,below _ child h⟩
    have := low.zero hs ch (by have := h.le;omega)
    omega
  rcases anc0_total past path with under|back
  · have := below _ ch under
    omega
  by_cases e : i = k
  · subst k;have := g.here;omega
  have := anc0_e0_lt back e
  omega



theorem ZeroAbove.end_parent (hs : standard M) (g : ZeroAbove M a i)
    (path : Anc0 M i j) (off : ¬ Anc0 M i (j+1)) (jl : j < M.length)
    (jump : upg M j = some k) (hp : par M 1 j = some p) : p ≤ a := by
  have := path.le
  have dep : entry M 0 (j+1) ≤ entry M 0 i := by
    by_contra! gt
    apply off
    apply path_of_depth (by omega)
    intro t lo hi
    rcases hi.eq_or_lt with rfl|lt
    · exact gt
    exact anc0_interval path _ lo (by omega)
  have lim : entry M 0 k ≤ entry M 0 i := by
    by_cases eq : k = j+1
    · rwa [eq]
    exact (upg_climb_e0 jump eq).le.trans dep
  exact g.shallow_parent hs path lim jl jump hp

theorem StableFrame.external_low (f : StableFrame M x b a r u m)
    (pos : 0 < l) (old : l < u) (hp : par M 1 (a+l) = some i) (lt : i < a) :
    entry M 1 (x+l) ≤ entry M 1 x := by
  have := f.len
  have := f.size
  have := f.gap.size
  have path := anc_between f.target.path (a+l) (by omega) (by omega)
  have pa : Anc0 M i a := anc_between (anc0_of_par M 1 _ _ hp) a lt.le (by omega)
  have lower (k) (ak : Anc0 M a k) (ha : Anc0 M k (a+l)) :
      entry M 1 (a+l) ≤ entry M 1 k := by
    by_cases e : k = a+l
    · rw [e]
    exact (par1_facts hp).2.2.2 _ (pa.trans ak) ha (by have := ak.le;omega) e
  have ng := unguarded (by omega : a < a+l) (lower a (.refl _) path) (.refl _)
  have eq := f.gap.same.low_middle old (by omega) (by omega) ng
  have sub := (f.gap.same.ancestor old.le (Nat.zero_le l) (f.gap.same.depth old)).mpr path
  change Anc0 M x (x+l) at sub
  by_contra! high
  apply ng
  apply (f.gap.same.guarded old (by omega) (by omega)).mp
  apply (le1_window (by omega) sub).mpr
  intro k hk h ne
  have := hk.le
  have := h.le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  by_contra! low
  have e := f.gap.same.low_middle (by omega : q < u) (by omega) (by omega)
    (mt (f.gap.same.guarded (by omega) (by omega) (by omega)).mpr
      (unguarded (by omega : x < x+q) low (.refl _)))
  have ha := (f.gap.same.ancestor old.le (by omega : q ≤ l) (f.gap.same.depth old)).mp h
  have := lower _ (anc_between path _ (by omega) ha.le) ha
  omega




theorem PastNode.low_strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (hr : rk true a < rk true n) (end' : u = l+1)
    (bot : entry M 2 (x+l) = 0) (diff : PastStrict M x b a l false)
    (low : entry M 1 (x+l) ≤ entry M 1 x) :
    LowSpan M rk x b a u l ∧
    (valuation (M.take b)).o (x+l) < (valuation M).o (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have small := pt.rank H.std hv h.rank f.gap.same f.gap.size.le f.right bot
  have gain := (pt.growth f bound (((h.rank _ (by omega)).1.trans small).trans hr) diff).gain
  have right := (output h hh (by omega) (small.trans hr)).1
  have gt : (valuation (M.take b)).o (x+l) < (valuation M).o (a+l) := by
    rw [o_cl_eq (consistent (Sibling.take H.std).1 (Sibling.take H.std).2)
      (hv _ f.size).1.1 (by rw [List.length_take];omega),right]
    exact psi_lt_psi_z_iff.mpr (.inl diff)
  refine ⟨⟨by omega,pt.old,by rw [show a+u-1=a+l by omega];exact .refl _,low,
    (e2_of_col (f.gap.same l pt.old)).trans bot,small,.inr ?_,gt.le⟩,gt⟩
  rw [o_cl_eq (consistent (Sibling.take H.std).1 (Sibling.take H.std).2)
    (hv _ f.gap.size).1.1 (by rw [List.length_take];omega),right]
  exact psi_lt_psi_z_iff.mpr (.inl gain)

#print axioms StableFrame.external_low
#print axioms PastNode.low_strict
#print axioms ZeroAbove.end_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

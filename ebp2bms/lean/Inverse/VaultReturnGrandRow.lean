import Inverse.VaultReturnLeading

/-! # Decreasing rows of all grandchildren of a bump

The output call of the bump itself need not have been evaluated.
The rank of the subscript of its parent suffices.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure BumpAt (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (y : Nat) : Prop where
  positive : entry M 1 y ≠ 0
  bottom : entry M 2 y = 1
  small : rk false y < rk true n
  prior : Before M p rk (rk false y)
  lower : BelowRank M rk (rk false y)

def Under (M : Mat) (y c : Nat) := c ∈ children M y ∧ col M c = bump M y

theorem Stage.bump (ctx : Stage M p n rk d j t s false) (bad : WeightCase M d j t s) :
    BumpAt M p n rk (j+s) :=
  ⟨bad.positive,bad.bottom,ctx.small,ctx.prior,ctx.lower⟩

namespace BumpAt

theorem rank (h : Ready M (valuation M) rk n) (v : BumpAt M p n rk y)
    (hc : Under M y c) (hk : k ∈ children M c) : rk true k < rk false y :=
  ((h.rank _ ((mem_children hc.1).1.trans (mem_children hc.1).2)).2.2 v.positive).2.2
    (by rw [v.bottom];decide) c hc.1 hc.2 k hk

theorem lower_label (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (v : BumpAt M p n rk y)
    (hb : Under M y b) (ha : a ∈ children M b)
    (hc : Under M y c) (hk : k ∈ children M c) (hlt : entry M 1 k < entry M 1 a) :
    (valuation M).o k < (valuation M).o a := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hba := bump_e1 hb.2
  have hca := bump_e1 hc.2
  have hl := X.loc.2.1 b a (e2_of_col hb.2) ha
  have hxa := (mem_children ha).2
  have hka := (mem_children hk).2
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 a)
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hma := anc0_of_par M 1 m a hp
  have hmb := anc0_par hma (par_lt _ _ _ _ hp).ne (mem_children_iff.mp ha).2
  have hmy := anc0_par hmb (by intro e;subst m;omega) (mem_children_iff.mp hb.1).2
  have hya := (anc0_of_child hb.1).trans (anc0_of_child ha)
  have hga := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hxa)) hp hxa
  have hw := (le1_window hxa hma).mp hga
  have hg := (le1_window ((mem_children hb.1).1.trans (mem_children hb.1).2) hmy).mpr
    (fun u hu hv hn => hw u hu (hv.trans hya) hn)
  have hrk := (h.rank _ hka).1.trans (v.rank h hc hk)
  have hra := (h.rank _ hxa).1.trans ((v.rank h hb ha).trans v.small)
  have hlim : (valuation M).v k ≤ (valuation M).v m := by
    apply ceiling H h hh v.prior ((guard_rank h.rank hg).trans_lt v.small)
      (hmy.trans (anc0_of_child hc.1)) hc.2 hk hrk v.small (by omega) (by omega)
    intro r ha' hn hl
    have hry := anc0_par (anc0_par ha' hn (mem_children_iff.mp hk).2)
      (by intro e;subst r;omega) (mem_children_iff.mp hc.1).2
    exact earlier_of_guard hg hry (by omega)
  obtain ⟨_,hu⟩ := o_psi_sub h.cons hxa
  obtain ⟨_,hw⟩ := o_psi_sub h.cons hka
  rw [sf_ot (h.sub _ hxa hra)] at hu
  rw [sf_ot (h.sub _ hka (hrk.trans v.small))] at hw
  rw [hu,hw]
  exact psi_lt_psi_z_iff.mpr (.inl (hlim.trans_lt
    (strict_guard h hga (par_lt _ _ _ _ hp).ne' hra)))

theorem decreasing (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk y) (hc : Under M y c)
    (ha : a ∈ children M c) (hk : k ∈ children M c) (hle : a ≤ k) :
    (valuation M).o k ≤ (valuation M).o a := by
  rcases lt_or_eq_of_le (child_mid H.std ha hk hle) with lt|eq
  · exact (v.lower_label H h hh hc ha hc hk lt).le
  have X := (sInvXJ_std H.std.1 H.std.2).1
  apply sibling_offset H hv h hh v.lower ha hk hle (s:=0) _ (mem_children hk).2
    (v.rank h hc hk) ((v.rank h hc ha).trans v.small)
  intro u hu
  obtain rfl : u = 0 := by omega
  simp only [Nat.add_zero]
  rw [col_eq_entries,col_eq_entries,X.r0p _ _ (mem_children_iff.mp ha).2,
    X.r0p _ _ (mem_children_iff.mp hk).2,eq,
    grand_zero H.std hc.1 hc.2 ha,grand_zero H.std hc.1 hc.2 hk]

def rowAt (M : Mat) (c : Nat) := (children M c).map (valuation M).o

theorem row (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk y) (hc : Under M y c) : Row (rowAt M c) := by
  constructor
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hl := (mem_children hk).2
    exact ⟨h.out _ hl ((v.rank h hc hk).trans v.small),o_psi_form h.cons hl⟩
  rw [rowAt,List.pairwise_map]
  exact (children_sorted M c).imp_of_mem
    fun ha hk lt => v.decreasing H hv h hh hc ha hk (Nat.le_of_lt lt)

#print axioms row
end BumpAt
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

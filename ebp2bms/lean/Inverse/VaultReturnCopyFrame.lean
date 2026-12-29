import Inverse.VaultReturnCopyLinks

/-! # The three rows of a matched return and the bump predicate -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical

structure CopyFrame (P N : Mat) (i d r : Nat) : Prop extends CopyLinks P N i d where
  left : standard P
  right : standard N
  size : N.length = P.length+d
  valid : i < P.length
  zero : entry P 2 i = 0
  columns : ∃ q, ∀ x, i ≤ x → x < P.length →
    col N (x+d) = (entry P 0 x + q,
      entry P 1 x + (if TRIO.le1 P i x then r else 0),entry P 2 x)

theorem Heart.frame (hs : standard M) (h : Heart M i (i+d) r) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) (ht : 0 < t) :
    CopyFrame (M.take (i+t)) (M.take (i+d+t)) i d r := by
  refine ⟨h.links pos match' hl,Sibling.take hs,Sibling.take hs,
    by rw [List.length_take,List.length_take];omega,by rw [List.length_take];omega,
    by rw [entry_take M 2 (by omega),h.zero],entry M 0 (i+d)-entry M 0 i,?_⟩
  intro x hx hl'
  rw [List.length_take] at hl'
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [col_take M (by omega),show i+u+d = i+d+u by omega,match' u (by omega),
    entry_take M 0 (by omega),entry_take M 1 (by omega),entry_take M 2 (by omega),
    if_congr (take_guard (by omega : i+t ≤ M.length) (by omega : i+u < i+t)) rfl rfl]
  rfl

namespace CopyFrame
variable {P N : Mat} (f : CopyFrame P N i d r)
include f

theorem bot (x) (hx : i ≤ x) (hl : x < P.length) : entry N 2 (x+d) = entry P 2 x :=
  e2_of_col (f.columns.choose_spec x hx hl)

theorem positive (x) (hx : i < x) (hl : x < P.length) (g : TRIO.le1 P i x) :
    entry P 1 i < entry P 1 x := by
  have path := f.tree x hx.le hl
  exact (le1_window hl path).mp g x path (.refl _) hx.ne'

theorem middle_zero (x) (hx : i < x) (hl : x < P.length) :
    entry N 1 (x+d) = 0 ↔ entry P 1 x = 0 := by
  rw [e1_of_col (f.columns.choose_spec x hx.le hl)]
  split
  · rename_i guard
    have := f.positive x hx hl guard
    omega
  simp

theorem bump_eq (x c) (hx : i ≤ x) (hl : x < P.length) (hc : c ∈ children P x) :
    col N (c+d) = Ytosk.bump N (x+d) ↔ col P c = Ytosk.bump P x := by
  obtain ⟨xc,cl⟩ := mem_children hc
  have hp := (mem_children_iff.mp hc).2
  have path := f.tree x hx hl
  obtain ⟨q,hcol⟩ := f.columns
  have top := (sInvXJ_std f.left.1 f.left.2).1.toSInv.bumpE2 x c hc
  have same (e : col P c = Ytosk.bump P x) (gx : TRIO.le1 P i x) : TRIO.le1 P i c := by
    have ne : x ≠ i := by intro he;have := top e;rw [he,f.zero] at this;contradiction
    obtain ⟨m,hm,gm⟩ := le1_par1_down gx ne
    exact le1_par1_up gm (par1_same_of_eq cl hp (bump_e1 e) hm) cl
  rw [hcol c (by omega) cl,Ytosk.bump,e0_of_col (hcol x hx hl),e1_of_col (hcol x hx hl)]
  by_cases gc : TRIO.le1 P i c
  · have gx := guard_par path hp cl gc
    simp only [if_pos gc,if_pos gx,col_eq_entries,Ytosk.bump,Prod.mk.injEq];omega
  by_cases gx : TRIO.le1 P i x
  · rw [if_neg gc,if_pos gx]
    refine iff_of_false ?_ (fun e => gc (same e gx))
    intro e
    simp only [Prod.mk.injEq] at e
    have z := (sInvXJ_std f.left.1 f.left.2).1
    have one := z.r0p _ _ hp
    rcases Nat.eq_zero_or_pos r with hr|hr
    · exact gc (same (by rw [col_eq_entries,Ytosk.bump];simp only [Prod.mk.injEq];omega) gx)
    exact gc (guard_up path hp cl gx (by omega))
  simp only [if_neg gc,if_neg gx,col_eq_entries,Ytosk.bump,Prod.mk.injEq];omega

end CopyFrame


#print axioms Heart.frame
#print axioms CopyFrame.bump_eq
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

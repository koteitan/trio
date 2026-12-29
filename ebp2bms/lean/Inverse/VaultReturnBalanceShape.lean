import Inverse.VaultReturnLowControl

/-! # An index reversal ends at equal indices and a difference of depth one or two -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Cut.BumpAt
variable {L P : List T} {w E : T} {z' : Nat}

theorem IndexSlot.equal (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (al : a+u < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m) (bal : BumpBalance M x b a u m) :
    (valuation (M.take b)).v (x+m) = (valuation M).v (a+m) := by

  have := f.inside
  have ch := f.right
  have cl := f.left
  have := (mem_children ch).1
  have := (mem_children cl).1
  obtain ⟨mid,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have st := Sibling.take (i:=b) hs
  have lv := (hv _ bl).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have ot := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have rk' := ((h.rank _ (mem_children ch).2).2.2 (by omega)).2.2 (by omega)
  have right : Pieces (RowsAt M (a+m)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((rk' c hc hb k hm).trans (f.small.trans hr)),o_psi_form h.cons (mem_children hm).2⟩)
  have l := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp cl).2 (by omega))
    (lv.ot_v _ ((mem_children cl).1.trans hl)) left
  have r := subscript h.cons (mem_children ch).2 (by omega) (by omega) hp ot right
  have fix : add ((valuation M).v a) (weight (RowsAt (M.take b) (x+m))) =
      (valuation (M.take b)).v (x+m) :=
    (ab _ (isOT_sumN _ (fun e he => (left.terms e he).1)) (f.above.trans_eq l)).trans l.symm

  rw [bal.rows] at fix
  exact fix.symm.trans r.symm

def Shallow (M : Mat) (x u m : Nat) :=
  x+u ∈ children M x ∨ (x+u ∈ children M (x+m) ∧ entry M 2 (x+u) = 0)

theorem Broad.LowFrame.shallow (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : Broad.LowFrame M p n rk x b a r u m) (slot : OldSlot M x b i k a u z' E)
    (le : z' ≤ m) (hr : rk true a < rk true n)
    (sharp : Broad.Sharp M rk (rk false (a+m))) (bal : BumpBalance M x b a u m) :
    Shallow M x u m := by
  have := f.len
  have := f.size
  have := f.inside
  have := f.deep
  by_cases act : Anc0 M (x+m) (x+u)
  · obtain ⟨c,hc,sub⟩ := child_toward act (by omega) (by omega)
    obtain rfl : c = x+u := by
      refine sub.le.eq_or_lt.resolve_right ?_
      intro lt
      exact (bal.closed c (by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true lt⟩)).1 sub
    refine .inr ⟨hc,nonbump_zero H.std (f.source.high _ f.left (by omega)).2 hc ?_⟩
    intro eq
    have mem : x+u ∈ bumps (M.take b) (x+m) := mem_bumps.mpr
      ⟨by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true f.len⟩,
       by rw [col_take _ f.len,bump_take _ (by omega),eq]⟩
    rw [bal.all,children_take,List.mem_filter] at mem
    exact lt_irrefl _ (of_decide_eq_true mem.2)
  obtain ⟨c,hc,j,hj,inc,rev⟩ := f.gain H hv h hh hr sharp
  have := (mem_children hc).1
  have := (mem_children hj).1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  have span := f.span_of H hv h slot le hc hj inc rev
  have := span.old
  have suffix := (span.paths f.gap (by omega : l ≤ u-1) (by omega)).1
  have sub := (anc0_of_take ((anc0_of_child hc).trans (anc0_of_child hj))).trans suffix
  obtain ⟨e,he,path⟩ := child_toward (anc_between f.source.path (x+u) (by omega) (by omega))
    (by omega) (by omega)
  left
  rcases path.le.lt_or_eq with lt|rfl
  swap
  · exact he
  have ne : e ≠ x+m := by rintro rfl;exact act path
  rcases anc0_total (anc_between path (x+(u-1)) (by omega) (by omega)) sub with e|e
  · exact (not_anc_sib he f.left ne e).elim
  exact (not_anc_sib f.left he ne.symm e).elim


#print axioms IndexSlot.equal
#print axioms Broad.LowFrame.shallow
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

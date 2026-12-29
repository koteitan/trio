import Inverse.VaultReturnOldBranches

/-! # Cancel the different bases of the three bump weights -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem IndexSlot.weights (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (al : a+u < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m) :
    Pieces (RowsAt (M.take b) (x+m)) ∧ Pieces (RowsAt M (a+m)) ∧
    weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (a+m)) ∧
    weight (RowsAt (M.take (a+u)) (a+m)) < weight (RowsAt M (a+m)) := by
  have := f.inside
  have ch := f.right
  have cl := f.left
  have := (mem_children ch).1
  have := (mem_children cl).1
  obtain ⟨mid,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have par : par (M.take (a+u)) 1 (a+m) = some a := by rw [par_take _ _ _ (by omega),hp]
  have root := read_prefix hs hv (by omega : a+m < a+u) (mem_children ch).1 al.le (.inl par)
  have st := Sibling.take (i:=b) hs
  have old := Sibling.take (i:=a+u) hs
  have lv := (hv _ bl).1.1
  have av := (hv _ al).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have ha : a+m < (M.take (a+u)).length := by rw [List.length_take];omega
  have ot := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have prior : Pieces (RowsAt (M.take (a+u)) (a+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent old.1 old.2) av (mem_children hm).2)
  have rk' := ((h.rank _ (mem_children ch).2).2.2 (by omega)).2.2 (by omega)
  have right : Pieces (RowsAt M (a+m)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((rk' c hc hb k hm).trans (f.small.trans hr)),o_psi_form h.cons (mem_children hm).2⟩)
  have l := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp cl).2 (by omega))
    (lv.ot_v _ ((mem_children cl).1.trans hl)) left
  have r := subscript h.cons (mem_children ch).2 (by omega) (by omega) hp ot right
  have o := subscript (consistent old.1 old.2) ha (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) par (by rwa [root]) prior
  rw [root] at o
  have fix : add ((valuation M).v a) (weight (RowsAt (M.take b) (x+m))) =
      (valuation (M.take b)).v (x+m) :=
    (ab _ (isOT_sumN _ (fun e he => (left.terms e he).1)) (f.above.trans_eq l)).trans l.symm
  refine ⟨left,right,le_of_not_gt (fun lt => ?_),lt_of_not_ge (fun le => ?_)⟩
  · exact (fix.trans_le (f.upper.trans_eq r)).not_gt (add_lt_add_left _ lt)
  exact (o.symm.trans_lt (f.inc.trans_eq r)).not_ge (add_le_add_left _ le)

theorem weight_strict {A B : List (List T)} (ha : Pieces A) (hb : Pieces B)
    (hl : Leads (Leads (· > ·)) A B) : weight B < weight A := by
  have hp : Leads (· > ·) (A.map power) (B.map power) := by
    apply hl.map
    intro l hm r hn he
    exact omega_lt_omega (isOT_sumN _ (fun _ h => (hb _ hn _ h).1))
      (isOT_sumN _ (fun _ h => (ha _ hm _ h).1)) (sum_strict he (ha _ hm) (hb _ hn))
  obtain ⟨P,x,l,r,el,er,hd⟩ := hp
  apply omega_lt_omega (isOT_sumN _ (fun _ h => (hb.terms _ h).1))
    (isOT_sumN _ (fun _ h => (ha.terms _ h).1))
  exact sum_strict ⟨one::P,x,l,r,by rw [el];rfl,by rw [er];rfl,hd⟩ ha.terms hb.terms


#print axioms IndexSlot.weights
#print axioms weight_strict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

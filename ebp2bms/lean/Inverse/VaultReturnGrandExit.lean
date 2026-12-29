import Inverse.VaultReturnGrandFork

/-! # A high grandchild that ends before the cut passes the comparison to the next sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem HighGrand.exit (g : HighGrand M x m l) (hs : standard M) (zero : entry M 2 x = 0)
    (next : x+l+1 ∈ children M x) (mid : entry M 1 (x+l+1) = entry M 1 x+1)
    (top : entry M 2 (x+l+1) = 1) : upg M (x+l) = some (x+l+1) := by
  have := g.mid
  have := g.same
  have := (mem_children next).2
  unfold upg
  rw [if_neg (by have := g.zero;omega),g.par]
  exact if_pos ⟨par1_of_child (mem_children_iff.mp next).2 (by omega),by
    rw [entry_col M (x+l+1),(sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp next).2,top,zero,mid,g.same,g.mid]⟩

theorem HighGrand.no_more (g : HighGrand M x m l)
    (next : x+l+1 ∈ children M x) (eq : CL M (x+m) = D ++ (x+l)::F) : F = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have ch := cl_mem_children (show k ∈ CL M (x+m) by simp [eq,hk])
  have ord := cl_sorted M (x+m)
  rw [eq] at ord
  have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hk
  have := (mem_children g.leaf).1
  exact not_anc_sib g.child next (by omega) (anc_between (anc0_of_child ch) _ (by omega) lt)

theorem HighGrand.take (g : HighGrand M x m l) (hl : x+l < b) :
    HighGrand (M.take b) x m l := by
  have := (mem_children g.leaf).1
  have := (mem_children g.child).1
  constructor
  · rw [children_take,List.mem_filter];exact ⟨g.child,decide_eq_true (by omega)⟩
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega),g.mid]
  · rw [entry_take M 2 (by omega),g.top]
  · rw [children_take,List.mem_filter];exact ⟨g.leaf,decide_eq_true hl⟩
  · rw [entry_take M 1 hl,entry_take M 1 (by omega),g.same]
  · rw [entry_take M 2 hl,g.zero]

theorem HighGrand.ranked_jump (g : HighGrand M x m l) (hs : standard M)
    (h : Ready M (valuation M) rk n) (hr : rk true x < rk true n)
    (zero : entry M 2 x = 0) (br : HighBranch M x (x+u-1))
    (child : x+m ∈ CL M x) (next : x+(l+1) ∈ children M x) (old : l+1 < u) :
    rk false (x+(l+1)) < rk true x ∧ (valuation M).v (x+l) = (valuation M).v (x+(l+1)) := by
  have mem : x+l ∈ CL M (x+m) := List.mem_filter.mpr ⟨g.leaf,decide_eq_true (counted_zero g.zero)⟩
  obtain ⟨mid,top⟩ := br.high _ next (by omega)
  have jump := g.exit hs zero next mid top
  have hl := (mem_children g.leaf).2
  have sm := (h.rank _ hl).1.trans ((rank_at_child h mem).trans (rank_at_child h child))
  have pos : entry M 1 (x+l) ≠ 0 := by rw [g.same,g.mid];omega
  exact ⟨(((h.rank _ hl).2.2 pos).2.1 g.zero _ jump).trans sm,upgraded h hl (sm.trans hr) pos g.zero jump⟩

theorem empty_of_forward (hs : standard M) (hu : upg M c = some (c+1)) : CL M c = [] :=
  children_nil_next (fun ha => Nat.succ_ne_self c (leaf_of_upg_next (sInvXJ_std hs.1 hs.2).1.r0p hu _ ha))

structure GrandExit (M : Mat) (x b a u m l : Nat) : Prop where
  old : l+1 < u
  child : x+(l+1) ∈ children M x
  peer : a+(l+1) ∈ children M a
  exit : BranchExit (M.take b) x (x+m) (x+l)
  left : (valuation (M.take b)).v (x+l) = (valuation (M.take b)).v (x+(l+1))
  right : (valuation M).v (a+l) = (valuation M).v (a+(l+1))
  value : (valuation (M.take b)).o (x+l) = Om ((valuation (M.take b)).v (x+l))
  other : (valuation M).o (a+l) = Om ((valuation M).v (a+l))



theorem CountedSpan.exit (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (high : entry M 1 (x+l) = entry M 1 x+1) (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (old : l+1 < u) (child : x+l+1 ∈ children M x) :
    D = [] ∧ F = [] ∧ GrandExit M x b a u m l ∧ IndexSlot M rk x b a u (l+1) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := f.gap.size
  have y := cnt.tail
  obtain ⟨lc,rc,_,mem⟩ := y.grands H.std f high
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have st := Sibling.take (i:=b) H.std
  have peer := (f.gap.same.child_iff H.std (by omega) f.gap.size.le old).mp child
  have left' := lc.take (by omega : x+l < b)
  have next : x+l+1 ∈ children (M.take b) x := by
    rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩
  refine ⟨left'.no_more next ed,rc.no_more peer ef,?_⟩
  obtain ⟨mid,top⟩ := f.source.high _ child (by omega)
  obtain ⟨mid',top'⟩ := f.target.high _ peer (by omega)
  have jump := lc.exit H.std zero child mid top
  have up := left'.exit st (by rw [entry_take M 2 (by omega),zero]) next
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega),mid])
    (by rw [entry_take M 2 (by omega),top])
  have jump' := rc.exit H.std bot peer mid' top'
  have left := left_jump H.std hv f.size (by omega) jump
  obtain ⟨small,right⟩ := rc.ranked_jump H.std h hr bot f.target f.right peer old
  have source : (valuation (M.take b)).o (x+l) = Om ((valuation (M.take b)).v (x+l)) := by
    rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children left'.leaf).2,
      empty_of_forward st up];rfl
  have target : (valuation M).o (a+l) = Om ((valuation M).v (a+l)) := by
    rw [(output h hh (by omega) ((rank_at_child h mem).trans ((rank_at_child h f.right).trans hr))).1,
      empty_of_forward H.std jump'];rfl
  refine ⟨⟨old,child,peer,⟨left'.child,anc0_of_child left'.leaf,left'.par,left'.zero,
    (mem_children left'.leaf).2,.inr ⟨next,up⟩⟩,left,right,source,target⟩,?_⟩
  have al := f.gap.size
  have sa := Sibling.take (i:=a+u) H.std
  have ca := rc.take (by omega : a+l < a+u)
  have up' := ca.exit sa (by rw [entry_take M 2 (by omega),bot])
    (by rw [children_take,List.mem_filter];exact ⟨peer,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact mid')
    (by rw [entry_take M 2 (by omega)];exact top')
  have oldEq := left_jump H.std hv al (by omega) jump'
  have raw : (valuation (M.take (a+u))).o (a+l) = Om ((valuation (M.take (a+u))).v (a+l)) := by
    rw [o_cl_eq (consistent sa.1 sa.2) (hv _ al).1.1 (mem_children ca.leaf).2,
      empty_of_forward sa up'];rfl
  have inc := cnt.change.resolve_left (fun path =>
    not_anc_sib lc.child child (by have := (mem_children lc.leaf).1;omega)
      (anc_between ((anc0_of_child lc.leaf).trans path) _ (by have := (mem_children lc.leaf).1;omega) (by omega)))
  have low := lev_le_of_le y.low
  have upper := lev_le_of_le y.high
  rw [raw,source,Om,Om,lev_psi,lev_psi,oldEq,left] at low
  rw [target,source,Om,Om,lev_psi,lev_psi,right,left] at upper
  rw [raw,target,oldEq,right] at inc
  have pos := guard_high sa (hv _ al).1.1 (le1_par1_up
    (le1_self ((mem_children ca.child).1.trans (mem_children ca.child).2)) ca.par (mem_children ca.leaf).2)
    (par_lt _ _ _ _ ca.par)
  have root := read_prefix H.std hv (by omega : a+l < a+u) (par_lt _ _ _ _ rc.par) al.le (.inl ca.par)
  rw [root,oldEq] at pos
  refine ⟨child,peer,old,small,pos.trans_le low,low,upper,(low.trans upper).lt_of_ne ?_⟩
  intro he
  exact inc.ne (congrArg Om he)

#print axioms CountedSpan.exit
#print axioms HighGrand.ranked_jump
#print axioms HighGrand.no_more
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnInnerOpened

/-! # The concealed indices agree before the new summand appears -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem InnerOpening.prefix (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (win : Outrun (P ++ [w]) (kids (M.take (a+u)) a))
    (f : InnerOpening M x b a u c m) :
    ∃ e S, P ++ [w] = kids (M.take (x+u)) x ++ e::S := by
  obtain ⟨R,_,right⟩ := f.slot
  rw [List.map_cons] at right
  have := start.rightLen
  obtain ⟨eq,e,S,er,_⟩ := v.extra hs hv h (by omega) small last win right
  exact ⟨e,S,by rw [f.prefixEq,← eq];exact er⟩

theorem InnerOpening.index (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (win : Outrun (P ++ [w]) (kids (M.take (a+u)) a))
    (f : InnerOpening M x b a u c m) :
    (valuation (M.take (a+u))).v (a+m) = (valuation (M.take b)).v (x+m) ∧
    (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m) ∧
    (valuation M).v a < (valuation (M.take b)).v (x+m) := by
  have := f.left.old
  have := f.left.high
  have := (mem_children f.left.child).1
  have := start.before
  have := start.len
  have := start.rightLen
  have hl := start.size
  have ha := (h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt small))
  have ge := (last.path.absorbs H h hh prev small start.bot).2.1
  have lt := ge.trans_lt (strict_guard h last.heart.guard last.heart.before.ne' ha)
  have all := last.path.move last.toVisit
  have abs := (all.absorbs H h hh prev small start.bot).2.2
  obtain ⟨e,S,er⟩ := f.prefix H.std hv h small start last v win
  obtain ⟨R,whole⟩ := all.sublist
  rw [whole,er,List.append_assoc,List.append_assoc,List.cons_append] at front
  have stable := f.left.stable H.std hv (by omega) hl front
  have nb : TNB M (x+m) := by
    intro j hp
    rw [(mem_children_iff.mp f.left.child).2] at hp
    cases hp
    exact fun e => by have := bump_e1 e;omega
  have pair := (start.bound u v.long len (x+m) (by omega) (by omega) nb).2.2
  rw [show x+m+(y-x)=y+m by omega,stable] at pair
  have eq := pair.2.antisymm pair.1
  have st := Sibling.take (i:=b) H.std
  have lo := f.tall.above
  rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (by rw [List.length_take];omega :
    x+m < (M.take b).length),lev_psi] at lo
  refine ⟨?_,eq,lo⟩
  have guard := le1_par1_up (le1_self (by omega : x < M.length))
    (par1_of_child (mem_children_iff.mp f.left.child).2 (by omega)) (mem_children f.left.child).2
  have gd : TRIO.le1 M y (y+m) := (start.layer.guard (i:=0) (by omega : m < t) (by omega)).mp guard
  obtain ⟨_,δ,ed,map⟩ := (v.maps H.std hv h small start.toInnerStart len last v.long le_rfl).2
  have copy := (map.high (y+m) (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega) (by omega)).mpr gd)).2
  rw [show y+m+δ=a+m by omega,eq,← start.same] at copy
  rw [copy]
  rw [← start.same] at lt abs
  apply fixed_index st (prior_part hv _) (hv _ hl).1.1
    (by rw [entry_take M 2 (by omega : x < b),start.zero])
    (by rw [children_take,List.mem_filter];exact ⟨f.left.child,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),f.left.bot]) _ (h.sub _ last.size ha) lt abs lo
  intro top
  obtain ⟨leaf,bot,_⟩ := f.left.leaf H.std (by omega)
  have mem : x+u ∈ children (M.take (b)) (x+m) := by
    rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true (by omega : x+u < b)⟩
  have e := e2_of_col (bump_of_topped st mem top)
  rw [entry_take M 2 (by omega : x+u < b),bot] at e
  contradiction







theorem Layer.child_iff (hs : standard M) (g : Layer M x y t) (lt : m < t) :
    x+m ∈ children M x ↔ y+m ∈ children M y := by
  have := g.size
  have := g.before
  have X := (sInvXJ_std hs.1 hs.2).1
  have := g.depth m lt
  have anc := g.anc lt (Nat.zero_le m)
  simp only [Nat.add_zero] at anc
  constructor
  · intro ch
    have := (mem_children ch).1
    obtain ⟨k,hk,h⟩ := child_toward (anc.mp (anc0_of_child ch)) (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp ch).2
    have := X.r0p _ _ (mem_children_iff.mp hk).2
    obtain rfl : k = y+m := by by_contra ne;have := anc0_e0_lt h ne;omega
    exact hk
  intro ch
  have := (mem_children ch).1
  obtain ⟨k,hk,h⟩ := child_toward (anc.mpr (anc0_of_child ch)) (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = x+m := by by_contra ne;have := anc0_e0_lt h ne;omega
  exact hk

theorem InnerOpening.hidden (hs : standard M) (hv : Prior M)
    (start : StrictWindow M x b y t) (le : u ≤ t) (v : InnerEnd M y i a r u P)
    (f : InnerOpening M x b a u c m) :
    a+m ∈ children M a ∧ a+m ∉ CL (M.take (a+u)) a := by
  have := start.before
  have := start.rightLen
  have := v.size
  have := (mem_children f.left.child).1
  have := f.left.old
  refine ⟨(v.finish.child_iff hs (by omega) v.size (by omega)).mp
    ((start.layer.child_iff hs (by omega)).mp f.left.child),?_⟩
  have leaf := (f.left.leaf hs (by omega)).1
  have path := anc_between (anc0_of_child leaf) (x+u-1) (by omega) (by omega)
  have eq := hidden_row hs hv f.left.child f.left.old path f.left.hidden
  have late : 1 < m := by
    have := (unseen_child hs f.left.child f.left.high f.left.old f.left.hidden).1
    have i := above_source (anc0_of_child f.left.child) (mem_children f.left.child).1 this
    omega
  have count (q) (l : 1 < q) (lt : q ≤ u) :
      (CL (M.take (a+q)) a).length = (CL (M.take (x+q)) x).length := by
    have e := (start.rows _ l (lt.trans le)).keys x le_rfl (by omega)
    rw [show x+(y-x)=y by omega] at e
    simpa only [Divergence.kids,List.length_map,e] using congrArg List.length (v.rows q (by omega) lt)
  have len := count u v.long le_rfl
  have prev := count m late (by omega)
  obtain ⟨R,he⟩ := short_cl hs hv (by omega : a+m ≤ a+u) v.size a
  rw [he,List.length_append,eq] at len
  have nil := List.length_eq_zero_iff.mp (by omega : R.length = 0)
  rw [nil,List.append_nil] at he
  rw [he]
  intro h
  have := (mem_children (cl_mem_children h)).2
  rw [List.length_take] at this
  omega

theorem InnerOpening.pair (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (lower : Broad.BelowRank M rk (rk true y)) (room : a+u < M.length)
    (win : Outrun (P ++ [w]) (kids (M.take (a+u)) a))
    (f : InnerOpening M x b a u c m) : c = a+m ∧ OpeningPair M x a b u m := by
  obtain ⟨eq,_,lo⟩ := f.index H hv h hh prev small start len front last v win
  have := f.left.old
  have := start.len
  obtain ⟨hc,hn⟩ := f.hidden H.std hv start len v
  obtain ⟨mid,top⟩ := v.target.high _ hc (by omega)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp (cl_mem_children f.seen)).2
  have := X.r1s _ _ hp
  have := f.high
  have col' : col M (a+m) = col M c := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp hc).2,
      mid,top,f.top,show entry M 1 c = entry M 1 a+1 by omega]
  obtain ⟨S,slot,same⟩ := f.slot
  have all := last.path.move last.toVisit
  have eb := Broad.first_hidden H hv h hh (all.rank.trans_lt small) lower all.rank hc mid
    (by omega) room hn same slot col' (by
      rw [eq];exact (f.left.above H.std hv (by omega) start.size).trans_le f.order)
  subst c
  exact ⟨rfl,f.left,mid,top,hc,hn,f.seen,eq,lo,f.order⟩

#print axioms InnerOpening.pair
#print axioms InnerOpening.index
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

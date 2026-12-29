import Inverse.VaultReturnLowLayer

/-! # Fixed index at an empty argument in a nested chase -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem InnerSlot.index_slot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (gap : LayerGap M x a u)
    (len : x+u < b) (bl : b < M.length)
    (f : InnerSlot M x b y i k a u m E)
    (ne : (valuation (M.take (a+u))).v (a+m) ≠ (valuation M).v (a+m)) :
    IndexSlot M rk x b a u m := by
  have := f.inside
  have al := gap.room
  have ca := (mem_children (cl_mem_children f.second)).2
  have ra := (rank_at_child h f.second).trans hr
  have small := (h.rank _ ca).1.trans (rank_at_child h f.second)
  have st := Sibling.take (i:=b) H.std
  have xl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left := f.term.trans (o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl)
  have above := f.tall.above
  rw [left,lev_psi] at above
  have low := lev_le_of_le f.low
  have high := lev_le_of_le f.high
  have old := Sibling.take (i:=a+u) H.std
  rw [left,o_cl_eq (consistent old.1 old.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),lev_psi,lev_psi] at low
  rw [left,(output h hh ca ra).1,lev_psi,lev_psi] at high
  exact ⟨f.children.1,cl_mem_children f.second,f.inside,small,above,low,high,(low.trans high).lt_of_ne ne⟩



set_option maxHeartbeats 1000000 in
theorem InnerSlot.visible (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (empty : CL (M.take (a+u)) (a+m) = [])
    (fixed : (valuation (M.take (a+u))).v (a+m) = (valuation M).v (a+m)) :
    VisiblePair M x a b u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m) := by
  have := slot.pos
  have := slot.inside
  have := start.before
  have := start.rightLen
  have := start.len
  have := v.long
  have bl := start.size
  have hs := H.std
  have al := gap.room
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt small
  have lt := ((last.path.absorbs H h hh prev small start.bot).2.1.trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' ((h.rank _ last.size).1.trans hr)))
  have abs := (path.absorbs H h hh prev small start.bot).2.2
  have jl := (mem_children (cl_mem_children slot.second)).2
  have sm := (rank_at_child h slot.second).trans hr
  have ar := (output h hh jl sm).1
  have l := Sibling.take (i:=b) hs
  have xl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left := slot.term.trans (o_cl_eq (consistent l.1 l.2) (hv _ bl).1.1 xl)
  have st := Sibling.take (i:=a+u) hs
  have old := o_cl_eq (consistent st.1 st.2) (hv _ al).1.1
    (by rw [List.length_take];omega : a+m < (M.take (a+u)).length)
  have right := growing_list hs hv (by omega : a+m < a+u) al (by
    intro eq
    have lo := slot.inc
    rw [old,ar,fixed,eq,empty] at lo
    exact lt_irrefl _ lo)
  have active := gap.pull slot.inside right
  have upper := lev_le_of_le slot.low
  have lower := lev_le_of_le slot.high
  rw [left,old,fixed,lev_psi,lev_psi] at upper
  rw [left,ar,lev_psi,lev_psi] at lower
  have full := le_antisymm upper lower
  have above := slot.tall.above
  rw [left,lev_psi] at above
  obtain ⟨mid,bot⟩ := v.target.high _ (cl_mem_children slot.second) (by omega)
  have chi := slot.children.1
  have chj := slot.children.2.1
  obtain ⟨mx,tx⟩ := start.left.high _ chi (by omega)
  obtain ⟨my,ty⟩ := start.right.high _ chj (by omega)
  have su := Sibling.take (i:=y+u) hs
  have good := (hv _ (by omega : y+u < M.length)).1.1
  have ch : y+m ∈ Ytosk.children (M.take (y+u)) y := by
    rw [children_take,List.mem_filter];exact ⟨chj,decide_eq_true (by omega)⟩
  have high : entry (M.take (y+u)) 1 y < entry (M.take (y+u)) 1 (y+m) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  have guard := le1_par1_up (le1_self ((mem_children ch).1.trans (mem_children ch).2))
    (par1_of_child (mem_children_iff.mp ch).2 high) (mem_children ch).2
  have gt := guard_high su good guard (mem_children ch).1
  have root := start.root hs hv v.long len
  rw [root] at gt
  have eq := slot.copy
  rw [old,fixed,full,start.same,o_cl_eq (consistent su.1 su.2) good (mem_children ch).2,sh_psi_gt gt] at eq
  have gap' : LevelGap ((valuation M).v y) ((valuation M).v a) ((valuation (M.take b)).v (x+m)) := by
    rw [← start.same] at abs lt ⊢
    apply level_gap l (hv _ bl).1.1 _ _ _ lt.le (fun _ _ _ => rfl) abs above
    · rw [children_take,List.mem_filter];exact ⟨chi,decide_eq_true (by omega)⟩
    · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
    rw [entry_take M 2 (by omega),tx]
  have bound := (start.strict _ v.long len (x+m) (anc0_of_child chi)
    (by omega) ((nb_cut (by omega)).mpr slot.children.2.2)).2
  rw [show x+m+(y-x)=y+m by omega] at bound
  have peer := bound.upper.eq_or_lt.resolve_right (by
    intro small'
    have triple := gap'.force su good
      (anc0_to_take (anc_between start.right.path (y+u-1) (by omega) (by omega)) (by omega : y+u-1 < y+u))
      (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),start.bot])
      ch high (by rw [entry_take M 2 (by omega),ty]) root (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans hr))
      lt small' (psi.inj eq).1.le
    have size := triple.size
    rw [List.length_take] at size
    exact no_triple_before hs active (by omega) (by omega)
      (start.layer.triple hs (by omega) chj (by omega) triple.lift))
  have fix := (of_not_not fun ne => (bound.strict ne).ne peer).symm.trans peer
  refine ⟨⟨?_,mid,bot,cl_mem_children slot.second,right,empty,slot.second,full,above,
    slot.term.symm.trans_le slot.high⟩,peer⟩
  apply first_visible hs hv (by omega) bl chi mx tx (by omega) active _ fix
  obtain ⟨_,map⟩ := (v.maps hs hv h small start.toInnerStart len last v.long le_rfl).2.explicit
  have one := map.cl (y+m) (by omega) (by rw [List.length_take];omega)
  have two := (start.rows _ v.long len).keys (x+m) (by omega) (by omega)
  have := v.before
  rw [show x+m+(y-x)=y+m by omega] at two
  rw [show y+m+(a-y)=a+m by omega,empty,two] at one
  simpa using one.symm


#print axioms InnerSlot.visible
#print axioms InnerSlot.index_slot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

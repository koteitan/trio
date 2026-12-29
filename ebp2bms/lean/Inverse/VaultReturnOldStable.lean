import Inverse.VaultReturnOldDepth

/-! # The three indices agree when the old argument is nonempty -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {E w : T}

structure StableSlot (M : Mat) (x b i k a u m : Nat) : Prop where
  left : CL (M.take (x+u)) (x+m) ≠ []
  right : CL (M.take (a+u)) (a+m) ≠ []
  short : (valuation (M.take (x+u))).v (x+m) = (valuation (M.take b)).v (x+m)
  source : (valuation M).v (i+m) = (valuation (M.take b)).v (x+m)
  target : (valuation M).v (a+m) = (valuation (M.take b)).v (x+m)
  above : (valuation M).v a < (valuation (M.take b)).v (x+m)
  before : i+m < k

set_option maxHeartbeats 800000 in
theorem OldSlot.stable (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (hn : CL (M.take (a+u)) (a+m) ≠ []) :
    StableSlot M (d+s) (d+t+1) i k a u m := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := slot.pos
  have := v.len
  have := v.long
  have al := gap.size
  have := last.heart.before
  have hy : j+s < M.length := by omega
  have hl : d+t+1 < M.length := by omega
  have il : i+u < M.length := by omega
  have path := last.path.move last.toVisit
  have sm := last.path.rank.trans_lt ctx.small
  have hr := last.smaller.trans sm
  have chi := cl_mem_children slot.first
  have cha := cl_mem_children slot.second
  have ci := (mem_children chi).2
  have ca := (mem_children cha).2
  have ri := (rank_at_child h slot.first).trans sm
  have ra := (rank_at_child h slot.second).trans hr
  have st := Sibling.take (i:=d+t+1) H.std
  have xl : d+s+m < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have left := slot.term.trans (o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 xl)
  have above := slot.tall.above
  rw [left,lev_psi] at above
  have sub := lev_le_of_le slot.sub
  rw [left,(output h hh ci ri).1,lev_psi,lev_psi] at sub
  have low := lev_le_of_le slot.low
  have high := lev_le_of_le slot.high
  have old := Sibling.take (i:=a+u) H.std
  rw [left,o_cl_eq (consistent old.1 old.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),← index_fixed H.std hv al.le hn,lev_psi,lev_psi] at low
  rw [left,(output h hh ca ra).1,lev_psi,lev_psi] at high
  have ch := slot.left_child
  have mid := ((rise.branch H.std hz).high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have guard := le1_par1_up (le1_self (by omega)) hp (mem_children ch).2
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  obtain ⟨_,q,ex,map⟩ := path.branchStep H.std hv h g rise ctx.small gap.same al.le v.long root
  have nn : CL (M.take (d+s+u)) (d+s+m) ≠ [] := by
    intro nil
    have e := map.cl (d+s+m) (by omega) (by rw [List.length_take];omega)
    rw [show d+s+m+q = a+m by omega,nil,List.map_nil] at e
    exact hn e
  have short := (index_fixed H.std hv (by omega) nn).symm.trans
    (index_fixed H.std hv hl.le (by
      obtain ⟨R,er⟩ := short_cl H.std hv v.len.le hl.le (d+s+m)
      simp [er,nn]))
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have hi := last.heart.before.trans last.size
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have le := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have lv := (le.trans last.ge).trans_lt above
  have src := last.path.index H.std hv h g rise ctx.small v.start il.le v.long slot.inside guard
    (by rw [short];exact lv.le)
  rw [short] at src
  have bound := (le_shf_self base ot le ((hv _ hl).1.1.ot_v _ xl) lv.le).trans_eq src.symm
  have later := (prior_v_le H.std hv (by omega : i+m < i+u) (by have := H.len;omega : i+u ≤ p)
    (by have := H.len;omega)).trans ((grow H h hh (by have := H.len;omega : i+m < p)).2
      ((h.rank _ ci).1.trans ri))
  have same := sub.antisymm (bound.trans later)
  refine ⟨nn,hn,short,same,low.antisymm high,above,slot.before.lt_of_ne ?_⟩
  intro e
  exact above.ne (last.value.trans (by rwa [← e]))


#print axioms OldSlot.stable
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

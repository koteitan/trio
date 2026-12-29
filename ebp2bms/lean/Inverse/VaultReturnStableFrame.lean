import Inverse.VaultReturnStableRow

/-! # The two output comparisons give lexicographic inequalities at the stable slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T}

structure StableFrame (M : Mat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  left : x+m ∈ children M x
  right : a+m ∈ CL M a
  source : HighBranch M x (b-1)
  target : HighBranch M a (a+u-1)
  guard : GuardTransfer M x a
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  lt : (valuation (M.take b)).v x < (valuation M).v a
  seen : CL (M.take (x+u)) (x+m) ≠ []
  first : ¬ Outrun (kids (M.take (a+u)) (a+m)) (kids (M.take b) (x+m))
  second : ¬ Outrun (kids (M.take b) (x+m)) (kids M (a+m))

theorem StableSlot.frame (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (st : StableSlot M (d+s) (d+t+1) i k a u m) :
    StableFrame M (d+s) (d+t+1) a (r+1) u m := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have := v.long
  have al := gap.size
  have hl : d+t+1 < M.length := by omega
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have ch := slot.left_child
  have br : HighBranch M (d+s) (d+t+1-1) := rise.branch H.std hz
  obtain ⟨mid,top⟩ := br.high _ ch (by omega)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  obtain ⟨_,q,eq',map⟩ := path.branchStep H.std hv h g rise ctx.small gap.same al.le v.long root
  rw [eq,show q = a-(d+s) by omega] at map
  have strict := ((last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1).trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' ((h.rank _ last.size).1.trans hr))
  rw [eq] at strict
  refine ⟨gap,v.finish.before,v.len,hl,slot.inside,ch,slot.second,br,v.target,
    path.transfer H.std hv g ctx.within (eq.trans full),map,strict,st.left,?_,?_⟩
  · have l := Sibling.take (i:=d+t+1) H.std
    have r' := Sibling.take (i:=a+u) H.std
    have len : d+s+m < (M.take (d+t+1)).length := by rw [List.length_take];omega
    have len' : a+m < (M.take (a+u)).length := by rw [List.length_take];omega
    obtain ⟨mid',top'⟩ := v.target.high _ (cl_mem_children slot.second) (by omega)
    apply no_outrun_below (cl_vals (consistent r'.1 r'.2) (hv _ al).1.1 len')
      (cl_vals (consistent l.1 l.2) (hv _ hl).1.1 len) _
      (prior_raised_row H hv ht al (cl_mem_children slot.second) (by omega) top')
    have bound := slot.low
    have same := (index_fixed H.std hv al.le st.right).symm.trans st.target
    rw [slot.term,o_cl_eq (consistent l.1 l.2) (hv _ hl).1.1 len,
      o_cl_eq (consistent r'.1 r'.2) (hv _ al).1.1 len',← same] at bound
    exact le_of_not_gt (fun h' => bound.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))
  · have l := Sibling.take (i:=d+t+1) H.std
    have len : d+s+m < (M.take (d+t+1)).length := by rw [List.length_take];omega
    have sm := (rank_at_child h slot.second).trans hr
    have len' := (mem_children (cl_mem_children slot.second)).2
    apply no_outrun_below (cl_vals (consistent l.1 l.2) (hv _ hl).1.1 len)
      (earlier_row h hh len' sm) _ (prior_raised_row H hv ht hl ch (by omega) top)
    have bound := slot.high
    rw [slot.term,o_cl_eq (consistent l.1 l.2) (hv _ hl).1.1 len,
      (output h hh len' sm).1,st.target] at bound
    exact le_of_not_gt (fun h' => bound.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))


#print axioms StableSlot.frame
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

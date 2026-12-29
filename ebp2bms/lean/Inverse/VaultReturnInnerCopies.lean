import Inverse.VaultReturnInnerStill

/-! # Transport through each shorter prefix inside the outer branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


structure OuterCopies (M : Mat) (x b a u : Nat) : Prop where
  zero : entry M 2 x = 0
  ot : isOT ((valuation M).v a) = true
  root : ∀ q, 1 < q → q ≤ u →
    (valuation (M.take (x+q))).v x = (valuation (M.take b)).v x
  maps : ∀ q, 1 < q → q ≤ u →
    BranchMap (M.take (x+q)) (M.take (a+q)) x (a-x)
      ((valuation (M.take b)).v x) ((valuation M).v a)

theorem CountedSpan.copies (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F) :
    OuterCopies M (d+s) (d+t+1) a u := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := cnt.frame.inside
  have := cnt.frame.len
  have gap := cnt.frame.gap
  have := gap.size
  have := cnt.frame.before
  have hl := cnt.frame.size
  have br := cnt.frame.source
  have path := last.path.move last.toVisit
  have ch := cnt.frame.left
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))

  have root (q) (pos : 1 < q) (len : q ≤ u) :
      (valuation (M.take (d+s+q))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s) := by
    have first := first_child rise.child
    have hi := (br.high _ first (by omega)).1
    exact (high_read H.std hv (by omega) pos first (by omega)).trans full.symm
  refine ⟨(g.same s ctx.within).2.2.trans rise.bottom,
    h.sub _ last.size ((h.rank _ last.size).1.trans (path.rank.trans_lt ctx.small)),root,?_⟩
  intro q pos len
  obtain ⟨_,z,ea,map⟩ := Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r+1)
    (fun _ h' => gap.same _ (by omega)) (by omega) pos ((root q pos len).trans eq.symm)
  rw [eq,show z = a-(d+s) by omega] at map
  exact map

theorem CountedSpan.inner_still (hs : standard M) (hv : Prior M)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (bound : BranchBounds M x b a u m) (copies : OuterCopies M x b a u)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (past : z'+1 < t) (le : t ≤ u)
    (last : TRIO.le1 M (x+z') (x+t-1))
    (path : Anc0 M (x+m) c) (hl : c < x+t) (nb : TNB (M.take (x+t)) c) :
    (valuation (M.take (a+t))).o (c+(a-x)) = (valuation (M.take (x+t))).o c ∧
    (valuation (M.take (a+t))).v (c+(a-x)) = (valuation (M.take (x+t))).v c := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have lt := (mem_children f.left).1
  have := cur.path.le
  have := cnt.before_node cur
  have pos : 1 < t := by omega
  have endPath := cur.path.trans (row_one last)
  have br : HighBranch M x (x+t-1) := ⟨(anc0_of_child f.left).trans endPath,
    fun _ hc l => f.source.high _ hc (by omega)⟩
  have link := copies.maps _ pos le
  have fix := cnt.inner_fixed hs hv bound (by omega) le
  have gt := f.lt
  rw [← copies.root t pos le] at link fix gt
  refine BranchMap.still_below (Sibling.take hs) (hv _ (by omega)).1.1 (br.take (by omega))
    (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),copies.zero])
    (by rw [children_take,List.mem_filter];exact ⟨f.left,decide_eq_true (by omega)⟩)
    (anc0_to_take endPath (by omega)) ?_ copies.ot gt fix link (anc0_to_take path hl)
    (by rw [List.length_take];omega) nb
  have e : x+z' ≠ x+t-1 := by omega
  left
  rw [par_take M 1 _ (by omega)]
  intro hp
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
  have := cur.left.high
  have := (le1_window last.2.1 (row_one last)).mp last _ (row_one last) (.refl _) e.symm
  omega


#print axioms CountedSpan.copies
#print axioms CountedSpan.inner_still
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

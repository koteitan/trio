import Inverse.VaultReturnZeroAdvance

/-! # Carry a comparison back past a successor-level or lower child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem LeadingEq.zero_lower (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (i+l) < rk true n)
    (f : LeadingEq M x b i l q) (safe : PriorSafe M)
    (leftChild : ZeroChild M (x+l) (x+q)) (rightChild : ZeroChild M (i+l) (i+q))
    (up : entry M 1 (x+l) < entry M 1 (x+q) ↔ entry M 1 (i+l) < entry M 1 (i+q))
    (prev : Before M p rk (rk true (i+l)))
    (par : x+l ∈ CL (M.take b) c) (bl : b < M.length)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (i+l)) {A : List Nat}
    (ed : CL (M.take b) (x+l) = A ++ [x+q])
    (le : (valuation (M.take b)).o (x+q) ≤ (valuation M).o (i+q)) :
    (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l) := by
  obtain ⟨B,R,S,ed',ef,fixed⟩ := f
  have ord := cl_sorted (M.take b) (x+l)
  rw [ed] at ord
  obtain rfl := split_position (ed.symm.trans ed') ord
  have st := Sibling.take (i:=b) H.std
  have xl := (mem_children (cl_mem_children par)).2
  obtain ⟨lt,len⟩ := mem_children (cl_mem_children (show i+q ∈ CL M (i+l) by simp [ef]))
  have hl := lt.trans len
  have left := cl_vals (consistent st.1 st.2) (hv _ bl).1.1 xl
  have right := earlier_row h hh hl sm
  have alt : lev ((valuation M).o (i+q)) ≤ (valuation (M.take b)).v (x+l) ∨
      lev ((valuation M).o (i+q)) = lev ((valuation (M.take b)).o (x+q)) := by
    rw [same]
    rcases lt_or_ge (entry M 1 (i+l)) (entry M 1 (i+q)) with hi|lo
    · have ll := (mem_children (cl_mem_children (show x+q ∈ CL (M.take b) (x+l) by simp [ed]))).2
      rw [List.length_take] at ll
      exact .inr ((rightChild.successor H h hh sm hi).trans
        ((leftChild.level H.std hv safe bl par (by omega) up same).1 hi).symm)
    have flat : FlatChild M (i+l) (i+q) := ⟨rightChild.child,lo,rightChild.bot⟩
    exact .inl (flat.bound H h hh prev sm)
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl,(output h hh hl sm).1,← same,t2B,
    ed,ef,List.map_append,List.map_append,List.map_singleton,List.map_cons,fixed]
  change Row ((CL (M.take b) (x+l)).map _) at left
  rw [ed,List.map_append,List.map_singleton] at left
  rw [Divergence.kids,ef,List.map_append,List.map_cons,fixed] at right
  apply psi_le_psi_arg
  apply ordered_le right left
  rcases le.lt_or_eq with lt|e
  · obtain ⟨_,s,t,out⟩ := (row_append (a:=z) right).1.1 _ List.mem_cons_self
    right
    rw [out,lev_psi] at alt
    exact ⟨_,_,[_],s,t,by rw [← out],rfl,of_first (row_append (a:=z) left).1 (lt.trans_eq out)
      (by
        intro a b' hm _ ge ls
        rcases alt with low|eq
        · exact (ls.not_ge (low.trans ge)).elim
        rw [← List.mem_singleton.mp hm,lev_psi] at eq
        exact (ls.ne eq.symm).elim)⟩
  exact .inl ⟨S.map (valuation M).o,by simp [e]⟩


theorem CountedSpan.zero_common (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (_slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (under : Anc0 M (d+s+l) (d+s+z'))
    (lo : ZeroChild M (d+s+z') (d+s+q)) (old : q < u) :
    LeadingEq M (d+s) (d+t+1) a z' q ∧ LeadingEq M (d+s) (d+t+1) i z' q := by
  have f := cnt.frame
  have g := ctx.window
  have := f.len
  have := f.size
  have := f.before
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have := g.before
  have := (mem_children lo.child).1
  obtain ⟨lc,_,_,_⟩ := cnt.tail.grands H.std f high
  have := under.le
  have bot := lo.zero H.std lo.child le_rfl
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := last.path.rank.trans_lt ctx.small
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have start := first_child rise.child
  have mid := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+(q+1) ≤ M.length) (by omega) start (by omega)
  have full := high_read H.std hv (by omega : d+s+(t+1-s) ≤ M.length) (by omega) start (by omega)
  rw [show d+s+(t+1-s) = d+t+1 by omega] at full
  rw [← full,← eq] at root
  have link := Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r+1)
    (fun _ h' => gap.same _ (by omega)) (by omega) (by omega) root
  have src := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path (r:=r)
    (fun _ h' => v.start _ (by omega)) (by omega) (by omega) root
  obtain ⟨_,le,abs⟩ := path.absorbs H h hh ctx.prior ctx.small rise.bottom
  obtain ⟨_,le',abs'⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  rw [eq] at link src le abs le' abs'
  have pa := h.sub _ last.size ((h.rank _ last.size).1.trans hr)
  have pi := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  have common := lc.inner_common H.std hv under lo.child bot f.source f.size (by omega) (by omega) f.before zero link pa le abs
    cnt.stable.above
  have back := lc.inner_common H.std hv under lo.child bot f.source f.size (by omega) (by omega) (by omega) zero src pi le' abs'
    (last.ge.trans_lt cnt.stable.above)
  exact ⟨common,back⟩


#print axioms LeadingEq.zero_lower
#print axioms CountedSpan.zero_common
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

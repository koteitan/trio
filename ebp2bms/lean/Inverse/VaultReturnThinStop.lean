import Inverse.VaultReturnThinJump

/-! # Stop at the first difference and propagate the source bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem ThinTrack.end_here (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : ThinTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ThinBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (deep : Anc0 M (d+s+m) (d+s+z'+1))
    (stop : u = z'+1) : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  subst u
  have f := cnt.frame
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := pt.smaller.trans hr
  have rank := pt.smaller.trans_le path.rank
  have prev : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have sub := bridge.same.symm
  have := f.len
  have := f.size
  have := gap.size
  have st := Sibling.take (i:=d+t+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have xl : d+s+z' < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have ll := o_cl_eq cons good xl
  have rr := (output h hh (by omega : a+z' < M.length) sm).1
  have le := pt.high
  rw [ll,rr,sub] at le
  have eq' : t2B ((valuation (M.take (d+t+1))).v (d+s+z')) (valuation (M.take (d+t+1)))
      (CL (M.take (d+t+1)) (d+s+z')) ≤ t2B ((valuation M).v (a+z')) (valuation M) (CL M (a+z')) := by
    rw [sub]
    exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))
  have active (on : Anc0 M (d+s+z') (d+s+z'+1)) :
      d+s+z'+1 ∈ CL (M.take (d+t+1)) (d+s+z') :=
    child_of_grand st (by rw [entry_take M 2 (by omega),pt.left.here.1])
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
  have out : ¬ Anc0 M (a+z') (a+z'+1) := by
    intro on
    have right := child_of_grand H.std pt.right.here.1 on (by omega)
    have here := high_ancestor gap pt.old on
    have first := active here
    have fl : InnerFloor M (d+s) (d+t+1) a z' :=
      ⟨first,right,(counted_floor cons good first).trans eq',sub,f.size⟩
    have child := cl_mem_children (child_of_grand H.std pt.left.here.1 here (by omega))
    by_cases low : entry M 1 (d+s+z'+1) ≤ entry M 1 (d+s+z')
    · obtain ⟨b,gd,lt,mid,gt⟩ := cnt.thin_guard H hv ht h hh ctx rise eq last v gap slot
        bridge pt.old pt.path child (pt.left.here.2 _ child) (cl_mem_children right) low
      exact gt.not_ge (fl.low H hv h hh prev sm gd lt mid)
    exact fl.no_rise H hv h hh prev sm pt.right.here.1 (lt_of_not_ge low)
      (.inl (thin_direct H.std bridge gap pt.old child (cl_mem_children right)))
  rw [children_nil_next out] at eq' le
  refine ⟨?_,pt.high.antisymm ?_,fun off => (off deep).elim⟩
  · intro on
    have gt := (z_lt_psi _ _ _).trans_le ((counted_floor cons good (active on)).trans eq')
    exact lt_irrefl z gt
  rw [ll,rr,sub,children_nil_next out]
  exact psi_le_psi_arg (z_le _)

variable {A : List Nat} {U V : T}

theorem thin_lower_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (i+m) < rk true n)
    (before : x < i) (il : i+u < M.length) (len : x+u < b) (bl : b < M.length)
    (pos : 0 < m)
    (safe : PriorSafe M) (prev : Before M p rk (rk true (i+m)))
    (ch : x+m ∈ CL (M.take b) q) (src : Thin M (x+m)) (dst : Thin M (i+m))
    (old : CL (M.take (x+u)) (x+m) = A ++ [x+l])
    (left : CL (M.take b) (x+m) = A ++ [x+l])
    (map : BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (ot : isOT V = true) (ot' : isOT U = true) (le : V ≤ U)
    (eq : (valuation M).v (i+m) = (valuation (M.take b)).v (x+m))
    (last : i+l ∈ CL M (i+m) → (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l)) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  by_contra! less
  have rev := less.le
  apply less.ne
  have mpos : i < i+m := by omega
  obtain ⟨lt,ll⟩ := mem_children (cl_mem_children
      (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old]))
  rw [List.length_take] at ll
  have ml : i+m < M.length := by omega
  have mid := map.cl (x+m) (by omega) (by rw [List.length_take];omega)
  rw [old,List.map_append,List.map_singleton,show x+m+(i-x) = i+m by omega,
    show x+l+(i-x) = i+l by omega] at mid
  obtain ⟨R,er,stable,root⟩ := extend H.std hv il.le mid
  have mem : i+l ∈ CL M (i+m) := by simp [er]
  have bound := last mem
  have old' := extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left len.le,old] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])
  have frozen := old'.choose_spec.2.1
  rw [List.take_take,min_eq_left len.le] at frozen
  have st := Sibling.take (i:=b) H.std
  have hg := (hv _ bl).1.1
  have sz : x+m < (M.take b).length := by rw [List.length_take];omega
  rw [(output h hh ml sm).1,o_cl_eq (consistent st.1 st.2) hg sz,← eq] at rev ⊢
  have row := earlier_row h hh ml sm
  have no : ¬ Outrun (kids M (i+m)) (kids (M.take b) (x+m)) := by
    apply src.prefix_order H.std hv safe bl ch row
    · rw [← eq];exact dst.earlier_row_bound H h hh prev sm
    rw [argAt,← eq]
    exact le_of_not_gt (fun lt => rev.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))
  rw [Divergence.kids,Divergence.kids,er,left,List.map_append,List.map_append,List.map_cons,
     List.map_singleton,stable,frozen,List.map_map] at no
  have same := map_cancel (le:=no) (by
    intro j hj
    obtain ⟨lt',jl⟩ := mem_children (cl_mem_children
      (show j ∈ CL (M.take (x+u)) (x+m) by rw [old];exact List.mem_append_left _ hj))
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(map.high _ (by omega) jl g).1]
      exact le_sh ot ot' le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ jl)
    exact (map.low _ (by omega) jl g).1.ge)
  rw [same] at no
  have e := bound.antisymm (head_le (Outrun.cancel no))
  have nil : R = [] := by
    cases R with
    | nil => rfl
    | cons a R =>
      rw [e] at no
      exact (Outrun.cancel no (.inl ⟨_,_,rfl⟩)).elim
  rw [t2B,er,left,nil,List.map_append,List.map_append,List.map_singleton,List.map_singleton,
    stable,frozen,List.map_map,same,e]


theorem LevelEnd.lift_thin (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    {A : List Nat}
    (end' : LevelEnd M rk (d+s) (d+t+1) i a u m w')
    (outside : ¬ Anc0 M (d+s+m) (d+s+u))
    (pos : 0 < z') (sub : rk true (i+z') < rk true i)
    (safe : PriorSafe M)
    (pt : ThinTrack M rk (d+s) (d+t+1) i a u m z')
    (old : CL (M.take (d+s+u)) (d+s+z') = A ++ [d+s+w'])
    (left : CL (M.take (d+t+1)) (d+s+z') = A ++ [d+s+w'])
    (same : (valuation M).v (i+z') = (valuation (M.take (d+t+1))).v (d+s+z')) :
    (valuation (M.take (d+t+1))).o (d+s+z') ≤ (valuation M).o (i+z') := by
  have f := cnt.frame
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.long
  have := slot.inside
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have hi : i < M.length := by omega
  have start := f.left
  have up := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+u ≤ M.length) v.long
    (first_child rise.child) (by have := (f.source.high _ (first_child rise.child) (by omega)).1;omega)
  rw [← (read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children start).1 f.size.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp start).2 (by omega)))),← eq] at root
  obtain ⟨_,q,hq,map⟩ := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path v.start il.le v.long root
  rw [show q = i-(d+s) by omega] at map
  have hy : j+s < M.length := by omega
  obtain ⟨q',ch⟩ := pt.mem
  have prev : Before M p rk (rk true (i+z')) := fun nn lt =>
    ctx.prior nn ((lt.trans sub).trans_le last.path.rank)
  exact thin_lower_bound H hv h hh (sub.trans hr) (by omega) il v.len f.size pos safe prev ch pt.left.here pt.source.here old left
    map (h.sub _ hy ((h.rank _ hy).1.trans ctx.small)) (h.sub _ hi ((h.rank _ hi).1.trans hr))
    (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1 same
    (fun mem => (end'.finish outside).2 ((rank_at_child h mem).trans sub))




#print axioms ThinTrack.end_here
#print axioms LevelEnd.lift_thin
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnDirectBare

/-! # A new direct counted child forces a right child at least as high up to successor -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {A : List Nat} {U : T}

set_option maxHeartbeats 800000 in
theorem AllRaised.direct_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (child : d+s+u ∈ children M (d+s+z'))
    (row : MatchedRow M (d+s) (d+t+1) a u z' q A D' F') (up : z' < q)
    (fresh : d+s+u ∈ CL (M.take (d+s+u+1)) (d+s+z'))
    (ot : isOT U = true) (level : U ≤ lev ((valuation (M.take (d+t+1))).o (d+s+u)))
    (low : U ≤ succ ((valuation M).v (a+z'))) :
    ∃ k, k ∈ CL M (a+z') ∧ a+u ≤ k ∧ U ≤ (valuation M).v k := by
  have f := cnt.frame
  have := cur.old
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := slot.pos
  have := cur.path.le
  obtain ⟨sub,old,nb⟩ := row.child cur.path
  have pt : PastNode M (d+s) u m q := ⟨sub,old,direct_closed child up old,nb⟩
  have rank := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have sm := rank.trans ctx.small
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have rk' := rank_at_child h mem
  have le : (valuation M).o (a+q) ≤ (valuation (M.take (d+t+1))).o (d+s+q) :=
    le_of_not_gt (fun lt => cur.direct_upper H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on
      child pt up (mode:=true) (rk'.trans cur.smaller) lt)
  have st := Sibling.take (i:=d+t+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have left := o_cl_eq cons good (by rw [List.length_take];omega :
    d+s+q < (M.take (d+t+1)).length)
  have right := (output h hh (by omega : a+q < M.length) (rk'.trans sm)).1
  have above : U ≤ lev ((valuation M).o (a+q)) := by
    have prev : d+s+q ∈ CL (M.take (d+s+u)) (d+s+z') := by simp [row.old]
    have ch := cl_mem_children prev
    rw [children_take,List.mem_filter] at ch
    have top : entry M 2 (a+q) = 1 := (e2_of_col (gap.same _ old)).trans
      (cur.all _ ch.1 (by omega)).2
    obtain ⟨W,e,gt⟩ := positive_increment h sm mem (row_two H.std mem (by omega)) (by omega)
    rw [right,lev_psi,e]
    refine low.trans ?_
    rw [← add_one_eq_succ (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans sm))]
    exact add_le_add_left _ ((by decide : one ≤ omega one).trans gt)
  have same : lev ((valuation M).o (a+q)) = lev ((valuation (M.take (d+t+1))).o (d+s+q)) ∨
      (valuation M).o (a+q) = Om (lev ((valuation M).o (a+q))) := by
    rw [left,right,lev_psi,lev_psi]
    by_cases empty : CL (M.take (d+s+u)) (d+s+q) = []
    · have peer := f.link.cl _ (by omega : d+s < d+s+q) (by rw [List.length_take];omega)
      rw [show d+s+q+(a-(d+s)) = a+q by omega,empty,List.map_nil] at peer
      right
      rw [(pt.rows H.std hv f).2,peer];rfl
    exact .inl ((cnt.bounds H hv ht h hh ctx rise eq last v gap slot).equal_index
      H.std hv f sub old nb empty).symm
  obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : d+s+u+1 ≤ d+t+1) f.size.le (d+s+z')
  rw [cl_snoc H.std hv child fresh,row.old,List.append_assoc,List.singleton_append,
    List.append_assoc,List.cons_append,List.nil_append] at ed
  have xl : d+s+z' < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hl := cl_vals cons good xl
  rw [ed,List.map_append,List.map_cons,List.map_cons] at hl
  have hit := cur.high
  rw [o_cl_eq cons good xl,(output h hh (by omega) sm).1,cur.target.same,ed,
    List.map_append,List.map_cons,List.map_cons] at hit
  have er := row.right
  have terms := congrArg (List.map (valuation M).o) er
  rw [List.map_append,List.map_cons,row.same] at terms
  obtain ⟨e,R,tail,ge⟩ := bare_floor H hv h hh ctx.prior ctx.lower sharp ctx.small
    (by omega : a+z' < M.length) cur.right.here rank.le hl terms le same ot above level low
    (le_of_not_gt (fun gt => hit.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩))))
  cases F' with
  | nil => cases tail
  | cons k F' =>
    have km : k ∈ CL M (a+z') := by simp [er]
    have kl := (mem_children (cl_mem_children km)).2
    rw [← (List.cons.inj tail).1,(output h hh kl ((rank_at_child h km).trans sm)).1,lev_psi] at ge
    refine ⟨k,km,?_,ge⟩
    have ha : Anc0 M (a+z') (a+u) := of_not_not (fun neg => by
      have eq := of_not_not (fun he => neg (growing_list H.std hv
        (by omega : a+z' < a+u) gap.size he))
      rw [er,row.peer] at eq
      have := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at this;omega)
    obtain ⟨j',hj,hp⟩ := child_toward ha (by omega) gap.size
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.r0p _ _ (mem_children_iff.mp child).2
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    have := gap.same.depth cur.old
    have drop := gap.drop
    rw [entry_col M (a+u)] at drop
    simp only [TRIO.collt,heartCol] at drop
    obtain rfl : j' = a+u := by by_contra ne;have := anc0_e0_lt hp ne;omega
    by_contra! early
    have prev := cl_earlier hj km early
    rw [row.peer] at prev
    have ord := cl_sorted M (a+z')
    rw [er,← List.singleton_append (x:=a+q),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ prev _ List.mem_cons_self)


#print axioms AllRaised.direct_floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

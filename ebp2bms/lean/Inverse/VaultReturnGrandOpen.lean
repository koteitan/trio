import Inverse.VaultReturnGrandGuard

/-! # A newly exposed high child cannot reach the left term inside the matched branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {L' : List T}

set_option maxHeartbeats 850000 in
theorem AllRaised.exposed (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (start : Opened M (d+s+z') (d+s+q) (d+s+u))
    (left : kids (M.take (d+t+1)) (d+s+z') = kids (M.take (d+s+u)) (d+s+z') ++
      (valuation (M.take (d+t+1))).o (d+s+q)::L')
    (right : kids M (a+z') = kids (M.take (a+u)) (a+z') ++ (w'::F').map (valuation M).o)
    (tail : CL M (a+z') = CL (M.take (a+u)) (a+z') ++ w'::F')
    (order : (valuation (M.take (d+t+1))).o (d+s+q) ≤ (valuation M).o w') : False := by
  have f := cnt.frame
  have := start.high
  have := start.old
  have := f.len
  have := f.size
  have := f.before
  have := slot.pos
  have := cur.path.le
  have := gap.size
  have ch := start.child
  have := (mem_children ch).1
  have prev := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have sm := prev.trans ctx.small
  have mem : w' ∈ CL M (a+z') := by simp [tail]
  have hl : a+z' < M.length := by omega
  have seen : d+s+q ∈ CL (M.take (d+t+1)) (d+s+z') := by
    obtain ⟨R,e⟩ := short_cl H.std hv f.len f.size.le (d+s+z')
    rw [e];exact List.mem_append_left _ start.counted
  have tall := tall_counted (Sibling.take H.std) (hv _ f.size).1.1 seen
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),start.bot];decide)
  rw [cur.target.same] at tall
  obtain ⟨mid,top⟩ := large_shape H h hh (fun nn l => ctx.prior nn (l.trans prev)) sm
    hl cur.right.here mem (tall_large tall order)
  have hc := gap.same.child_inside H.std gap.size.le (by omega : q < u) ch
  have top' := (e2_of_col (gap.same _ (by omega : q < u))).trans start.bot
  have hq := gap.same.middle (by omega : q < u)
  rw [if_pos (guard_child ch cur.left.guard (cur.left.high.trans (by omega)))] at hq
  have := gap.same.base gap.pos (by omega)
  have := cur.target.offset
  have high : entry M 1 (a+q) = entry M 1 (a+z')+1 := by omega
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp (cl_mem_children mem)).2
  have := X.r1s _ _ hp
  have col' : col M (a+q) = col M w' := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp hc).2,
      high,top,top',show entry M 1 w' = entry M 1 (a+z')+1 by omega]
  have hidden : a+q ∉ CL (M.take (a+u)) (a+z') := by
    have map := f.link.cl _ (by omega : d+s < d+s+z') (by rw [List.length_take];omega)
    rw [show d+s+z'+(a-(d+s))=a+z' by omega] at map
    rw [map]
    rintro h'
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h'
    exact start.hidden ((show e = d+s+q by omega) ▸ he)
  have nb : TNB (M.take (d+s+u)) (d+s+q) := by
    intro e pe bad
    rw [par_take _ _ _ (by omega),(mem_children_iff.mp ch).2] at pe
    cases pe
    have := bump_e1 bad
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
    omega
  have pair := ((cnt.bounds H hv ht h hh ctx rise eq last v gap slot) _
    (cur.path.trans (anc0_of_child ch)) start.old nb).2
  rw [show d+s+q+(a-(d+s))=a+q by omega] at pair
  have ix := (pair.upper.antisymm ((start.stable H.std hv f.len f.size left).symm.trans_le pair.le))
  have e := Broad.first_hidden H hv h hh sm ctx.lower prev.le hc high (by omega) gap.size
    hidden right tail col' (by rw [ix];exact (start.above H.std hv f.len f.size).trans_le order)
  subst w'
  obtain ⟨jump,cap⟩ := unseen_child H.std hc high (by omega : a+q < a+u) hidden
  have index := stable_jump_end H hv h hh sm hc jump (by omega) gap.size right
  obtain ⟨leaf,bot,_⟩ := start.leaf H.std (by omega)
  have nil := Walk.empty (sInvXJ_std (Sibling.take H.std).1 (Sibling.take H.std).2).1.toSInv
    (by rw [List.length_take];omega : a+q < (M.take (a+u)).length) cap
  exact order.not_gt (cur.first_zero H hv ht h hh ctx rise eq last v gap slot cnt ch (by omega) leaf bot
    mem nil (index.symm.trans ix).le)



theorem still_row (hs : standard M) (hv : Prior M) (hu : u ≤ M.length)
    {A : List Nat} (old : CL (M.take u) i = A ++ [c]) (eq : CL M i = A ++ c::D)
    (same : (valuation M).o c = (valuation (M.take u)).o c) :
    kids M i = kids (M.take u) i ++ D.map (valuation M).o := by
  obtain ⟨_,_,e,_⟩ := extend hs hv hu old
  rw [Divergence.kids,Divergence.kids,eq,old,List.map_append,List.map_append,List.map_cons,
    List.map_singleton,List.append_assoc,List.singleton_append,e,same]

variable {A : List Nat}

set_option maxHeartbeats 850000 in
theorem AllRaised.gain (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (br : HighBranch M (d+s+z') (d+s+u))
    (deep : d+s+u ∉ children M (d+s+z'))
    (row : MatchedRow M (d+s) (d+t+1) a u z' q A D' F')
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z'))) :
    PastChange M rk (d+s) (d+t+1) a u q n true := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := cur.old
  have := gap.size
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have sm := (rank_at_child h mem).trans (cur.smaller.trans
    ((last.path.move last.toVisit).rank.trans_lt ctx.small))
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    row.same,List.map_cons,List.map_cons] at lose
  have no := Outrun.cancel lose
  have le := head_le no
  refine ⟨sm,?_,le⟩
  change (valuation (M.take (a+u))).o (a+q) < (valuation M).o (a+q)
  by_contra! rev
  have pair := row.lower
  have same := le.antisymm (rev.trans pair.upper)
  have re := rev.antisymm (pair.upper.trans le)
  have left := same.trans (re.trans (of_not_not (fun ne => (le.trans rev).not_gt (pair.strict ne))))
  have base := still_row (Sibling.take (i:=d+t+1) H.std) (prior_part hv _)
    (by rw [List.length_take];omega : d+s+u ≤ (M.take (d+t+1)).length)
    (by rw [List.take_take,min_eq_left f.len.le,row.old] :
      CL ((M.take (d+t+1)).take (d+s+u)) (d+s+z') = A ++ [d+s+q]) row.left
    (by rw [List.take_take,min_eq_left f.len.le];exact left)
  rw [List.take_take,min_eq_left f.len.le] at base
  have right := still_row H.std hv gap.size.le row.peer row.right re
  obtain ⟨e,ch,path⟩ := child_toward br.path (by omega) (by omega)
  have old := path.le.lt_of_ne (by rintro rfl;contradiction)
  obtain ⟨mid,top⟩ := br.high _ ch old.le
  obtain ⟨hidden,fresh⟩ := opening H.std hv f.len f.size base ch old path (by omega)
  have := (mem_children ch).1
  obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ e)
  have opened : Opened M (d+s+z') (d+s+q') (d+s+u) := ⟨ch,old,mid,top,hidden,fresh⟩
  have ne : D' ≠ [] := by
    rintro rfl
    obtain ⟨R,ed⟩ := short_cl H.std hv f.len f.size.le (d+s+z')
    have seen := List.mem_append_left R fresh
    rw [← ed,row.left,← row.old] at seen
    exact hidden seen
  cases D' with
  | nil => contradiction
  | cons e D' =>
    rw [List.map_cons] at base no
    have value := opened.slot H.std hv f.len f.size base
    rw [value] at base no
    have tail := fun win => no (by rw [same];exact Outrun.cons win _)
    cases F' with
    | nil => exact tail (.inl ⟨_,_,rfl⟩)
    | cons k' F' =>
      exact cur.exposed H hv ht h hh ctx rise eq last v gap slot cnt opened base right
        (by rw [row.right,row.peer,List.append_assoc,List.singleton_append]) (head_le tail)

#print axioms AllRaised.gain
#print axioms AllRaised.exposed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

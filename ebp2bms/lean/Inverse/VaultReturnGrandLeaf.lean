import Inverse.VaultReturnGrandBump

/-! # No changing high index can end at an immediate child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {A : List Nat}

theorem exposed_member (hs : standard M) (ch : c ∈ children M i)
    (hi : entry M 1 i < entry M 1 c) (leaf : u ∈ children M c)
    (bot : entry M 2 u = 0) (lt : u < b) : c ∈ CL (M.take b) i := by
  have := (mem_children ch).1
  have := (mem_children leaf).1
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩,
    decide_eq_true ⟨?_,?_⟩⟩
  · rw [col_take M (by omega),bump_take M (by omega)]
    intro eq
    exact hi.ne (bump_e1 eq).symm
  intro h
  have mem : u ∈ children (M.take b) c := by rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true lt⟩
  have eq := e2_of_col (bump_of_topped (Sibling.take hs) mem h.2)
  rw [entry_take M 2 lt,bot] at eq
  contradiction

theorem hidden_head (hs : standard M) (hv : Prior M) (ch : c ∈ children M i)
    (old : c < u) (len : u ≤ b) (size : b ≤ M.length)
    (hidden : c ∉ CL (M.take u) i) (mem : c ∈ CL (M.take b) i)
    (eq : CL (M.take b) i = CL (M.take u) i ++ D) : ∃ F, D = c::F := by
  have ord := cl_sorted (M.take b) i
  rw [eq] at ord mem
  have late := (List.mem_append.mp mem).resolve_left hidden
  cases D with
  | nil => contradiction
  | cons k D =>
    have le := first_new hs hv ch old len size eq
    obtain rfl := (List.mem_cons.mp late).resolve_right
      (fun h => le.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ h))
    exact ⟨_,rfl⟩

set_option maxHeartbeats 1200000 in
theorem AllRaised.index_deep (H : Data M p) (hv : Prior M)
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
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z'))) :
    d+s+u ∉ children M (d+s+q) := by
  intro leaf
  have f := cnt.frame
  have := f.len
  have := f.size
  have := f.before
  have := gap.size
  have := cur.old
  have := cur.path.le
  have := slot.pos
  have := pt.old
  have := (mem_children pt.child).1
  have rank := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have sm := rank.trans ctx.small
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,mid,bot⟩ := pt.peer H.std f cur
  obtain ⟨zero,full⟩ := cur.no_bump H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index leaf
  have copy := f.link.cl _ (by omega : d+s < d+s+q) (by rw [List.length_take];omega)
  rw [show d+s+q+(a-(d+s)) = a+q by omega,index.empty,List.map_nil] at copy
  have ne (mem : a+q ∈ CL M (a+z')) :
      (valuation M).o (a+q) < (valuation (M.take (d+t+1))).o (d+s+q) :=
    cur.first_zero H hv ht h hh ctx rise eq last v gap slot cnt pt.child pt.old leaf zero mem copy full.le
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨e,A,D',F',up,old,row⟩ := cur.row H.std hv f bound
  have mem : a+e ∈ CL M (a+z') := by simp [row.right]
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    List.map_cons,List.map_cons,row.same] at lose
  have no := Outrun.cancel lose
  by_cases same : e = q
  · subst e;exact (head_le no).not_gt (ne mem)
  have prev : d+s+e ∈ CL (M.take (d+s+u)) (d+s+z') := by simp [row.old]
  have lc := cl_mem_children prev
  rw [children_take,List.mem_filter] at lc
  have lt : e < q := by
    by_contra! le
    exact not_anc_sib pt.child lc.1 (by omega) (anc_between pt.path _ (by omega) (by omega))
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have past : PastNode M (d+s) u m e := ⟨sub,old,fun ha =>
    not_anc_sib lc.1 pt.child (by omega) (anc_between ha _ (by omega) (by omega)),nb⟩
  have eq' := (head_le no).antisymm (cur.previous_upper H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index leaf past
    up ((rank_at_child h mem).trans cur.smaller))
  have hidden {A : List Nat} {i k e : Nat} (eq : CL (M.take k) i = A ++ [e]) (j) (gt : e < j) :
      j ∉ CL (M.take k) i := by
    have ord := cl_sorted (M.take k) i
    rw [eq] at ord ⊢
    intro he
    rcases List.mem_append.mp he with mem|mem
    · exact gt.not_gt ((List.pairwise_append.mp ord).2.2 _ mem _ List.mem_cons_self)
    exact gt.ne (List.mem_singleton.mp mem).symm
  have oldL := hidden row.old (d+s+q) (by omega)
  have oldR := hidden row.peer (a+q) (by omega)
  have seen := exposed_member H.std pt.child (by omega) leaf zero f.len
  obtain ⟨S,rfl⟩ := hidden_head H.std hv pt.child (by omega : d+s+q < d+s+u)
    f.len.le f.size.le oldL seen (D:=D') (by rw [row.left,row.old,List.append_assoc,List.singleton_append])
  rw [eq',List.map_cons] at no
  cases F' with
  | nil => apply no;apply Outrun.cons;exact .inl ⟨_,_,rfl⟩
  | cons e F' =>
    have le : (valuation (M.take (d+t+1))).o (d+s+q) ≤ (valuation M).o e :=
      head_le (fun win => no (win.cons _))
    have rec' : CL M (a+z') = CL (M.take (a+u)) (a+z') ++ e::F' := by
      rw [row.right,row.peer,List.append_assoc,List.singleton_append]
    have found : e ∈ CL M (a+z') := by simp [row.right]
    have tall := tall_counted (Sibling.take H.std) (hv _ f.size).1.1 seen
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top];decide)
    rw [cur.target.same] at tall
    obtain ⟨high,bot'⟩ := large_shape H h hh (fun nn l => ctx.prior nn (l.trans rank))
      sm (by omega) cur.right.here found (tall_large tall le)
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have hp := (mem_children_iff.mp (cl_mem_children found)).2
    have := X.r1s _ _ hp
    have col' : col M (a+q) = col M e := by
      rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp ch).2,
        mid,bot,bot',show entry M 1 e = entry M 1 (a+z')+1 by omega]
    have op : Opened M (d+s+z') (d+s+q) (d+s+u) :=
      ⟨pt.child,by omega,hi,top,oldL,exposed_member H.std pt.child (by omega) leaf zero (by omega)⟩
    have hit := first_at_full H hv h hh sm ctx.lower rank.le ch mid (by omega)
      gap.size oldR index.gain.small rec' col' (by rw [full];exact (op.above H.std hv f.len f.size).trans_le le)
    subst e
    exact le.not_gt (ne found)


#print axioms AllRaised.index_deep
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

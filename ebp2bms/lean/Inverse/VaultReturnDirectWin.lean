import Inverse.VaultReturnDirectHidden

/-! # A direct difference gives strict lexicographic order throughout the bottom-zero path -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


set_option maxHeartbeats 800000 in
theorem AllRaised.direct_win (H : Data M p) (hv : Prior M)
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
    (br : HighBranch M (d+s+z') (d+s+u))
    (leaf : d+s+u ∈ children M (d+s+z')) :
    Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := cur.old
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨q,A,D',F',up,old,row⟩ := cur.row H.std hv f bound
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M (d+s) u m q := ⟨sub,old,direct_closed leaf up old,nb⟩
  have rank := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have sm := rank.trans ctx.small
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have le : (valuation M).o (a+q) ≤ (valuation (M.take (d+t+1))).o (d+s+q) :=
    le_of_not_gt (fun lt => cur.direct_upper H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on
      leaf pt up (mode:=true) ((rank_at_child h mem).trans cur.smaller) lt)
  have high := br.high _ leaf le_rfl
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    List.map_cons,List.map_cons,row.same]
  by_contra bad
  have no := Outrun.cancel bad
  have same := le.antisymm (head_le no)
  by_cases fresh : d+s+u ∈ CL (M.take (d+s+u+1)) (d+s+z')
  case neg =>
    exact (row.hidden H hv h hh f.len f.size cur.target gap leaf high.1 fresh sm).ne same
  obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : d+s+u+1 ≤ d+t+1) f.size.le (d+s+z')
  rw [cl_snoc H.std hv leaf fresh,row.old,List.append_assoc,List.singleton_append,
    List.append_assoc,List.cons_append,List.nil_append,row.left] at ed
  have e := (List.cons.inj (List.append_cancel_left ed)).2
  have counted : d+s+u ∈ CL (M.take (d+t+1)) (d+s+z') := by simp [row.left,e]
  have gt : succ ((valuation M).v (a+z')) < lev ((valuation (M.take (d+t+1))).o (d+s+u)) := by
    obtain ⟨W,level,step⟩ := tall_counted (Sibling.take H.std) (hv _ f.size).1.1 counted
      (by rw [entry_take M 1 (by omega),entry_take M 1 f.len];have := high.1;omega)
      (by rw [entry_take M 2 f.len,high.2];decide)
    rw [level,cur.target.same,← add_one_eq_succ (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans sm))]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le step)
  rw [same,e,List.map_cons] at no
  apply no
  apply Outrun.cons
  cases F' with
  | nil => exact .inl ⟨_,_,rfl⟩
  | cons j' F' =>
    have low := row.direct_low H hv h hh cur.target gap leaf
      (fun nn lt => ctx.prior nn (lt.trans rank)) sm
    exact .inr ⟨[],_,_,_,_,rfl,rfl,lt_of_not_ge (fun ge => gt.not_ge ((lev_le_of_le ge).trans low))⟩



theorem ZeroTrack.pivot (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (pt : ZeroTrack M rk x b i a u m l) (br : ZeroBridge M x b a (x+l) (a+l))
    (bl : b < M.length) (prior : Before M p rk (rk true y))
    (lower : Broad.BelowRank M rk (rk true y)) (sharp : Broad.Sharp M rk (rk true y))
    (sm : rk true y < rk true n) (rank : rk true a ≤ rk true y)
    (win : Outrun (kids (M.take b) (x+l)) (kids M (a+l))) :
    ∃ Q e, HighPivot M rk (a+l) (kids (M.take b) (x+l)) Q e ∧
      succ ((valuation M).v (a+l)) < lev e := by
  obtain ⟨c,mem⟩ := pt.mem
  have xl := (mem_children (cl_mem_children mem)).2
  have al := pt.right.guard.2.1
  have lt := pt.smaller.trans_le rank
  have st := Sibling.take (i:=b) H.std
  have good := (hv _ bl).1.1
  have src := consistent st.1 st.2
  refine high_pivot H hv h hh (fun nn l => prior nn (l.trans lt))
    (fun g out s hs l => lower g out s hs (l.trans lt))
    (fun g hs l => sharp g hs (l.trans lt)) (lt.trans sm) al pt.right.here
    (cl_vals src good xl) ?_ ?_ win
  · intro e he gt
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    rw [← br.same] at gt ⊢
    exact (high_in_prefix H.std hv safe bl mem pt.left.here hk gt).2.2
  have hit := pt.high
  rw [o_cl_eq src good xl,(output h hh al (lt.trans sm)).1,br.same] at hit
  exact le_of_not_gt (fun gt => hit.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))

#print axioms ZeroTrack.pivot
#print axioms AllRaised.direct_win
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

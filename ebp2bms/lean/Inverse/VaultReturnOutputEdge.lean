import Inverse.VaultReturnLastNode

/-! # Read the last visible child under the changing output -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

variable {A : List Nat}

theorem RisingOutput.row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q) :
    ∃ e A D F, q < e ∧ e < u ∧ MatchedRow M x b a u q e A D F := by
  obtain ⟨A,c,ea⟩ := (nil_or_snoc _).resolve_left out.old
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children (show c ∈ CL (M.take (x+u)) (x+q) by simp [ea]))
  rw [List.length_take] at le
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  obtain ⟨D,F,row⟩ := bound.row hs hv f (cur.path.trans (anc0_of_child pt.child)) ea
  exact ⟨e,A,D,F,by omega,by omega,row⟩

theorem MatchedRow.cancel (row : MatchedRow M x b a u q e A D F)
    (lose : ¬ Outrun (kids (M.take b) (x+q)) (kids M (a+q))) :
    ¬ Outrun ((valuation (M.take b)).o (x+e) :: D.map (valuation (M.take b)).o)
      ((valuation M).o (a+e) :: F.map (valuation M).o) := by
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    row.same,List.map_cons,List.map_cons] at lose
  exact Outrun.cancel lose

theorem RisingOutput.edge (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m)
    (cur : AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q) (row : MatchedRow M x b a u q e A D F)
    (off : ¬ Anc0 M (x+e) (x+u))
    (eq : (valuation (M.take b)).o (x+e) = (valuation M).o (a+e)) :
    ∃ k, x+u ∈ children M (x+q) ∧ entry M 2 (x+u) = 0 ∧
      a+u ∈ children M (a+q) ∧ k ∈ CL M (a+q) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  have := f.len
  have := f.size
  have := pt.old
  have top := (cur.all _ pt.child (by omega)).2
  have top' := (pt.peer hs f cur).2.2
  obtain ⟨lc,ll,zl⟩ := old_zero hs top (show x+e ∈ CL (M.take (x+u)) (x+q) by simp [row.old])
  obtain ⟨j,hj,sub⟩ := child_toward pt.path (by omega) (by omega)
  have le : x+e ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc lt.ne (anc_between sub _ lt.le (by omega))
  have bot := zero_after hs top lc zl hj le
  obtain rfl : j = x+u := by
    refine sub.le.eq_or_lt.resolve_right ?_
    intro lt
    obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+e := by simpa using congrArg List.getLast? (eb.symm.trans row.old)
    exact off (ex ▸ sub)
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u+1 ≤ b) f.size.le (x+q)
  rw [cl_snoc hs hv hj (zero_take hj bot (by omega)),row.old,List.append_assoc,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] at es
  have ed' := (List.cons.inj (List.append_cancel_left (row.left.symm.trans es))).2
  subst D
  have lost := row.cancel out.lose
  rw [eq,List.map_cons] at lost
  cases F with
  | nil => exact (lost (.inl ⟨_,_,rfl⟩)).elim
  | cons k R =>
    have mem : k ∈ CL M (a+q) := by simp [row.right]
    have child := cl_mem_children mem
    have late : a+u ≤ k := by
      by_contra! early
      have zero := nonbump_zero hs top' child
        (show Counted M (a+q) k from of_decide_eq_true (List.mem_filter.mp mem).2).1
      have old := zero_take child zero early
      rw [row.peer] at old
      have ord := cl_sorted M (a+q)
      rw [row.right,← List.singleton_append (x:=a+e),← List.append_assoc] at ord
      exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
    have path := anc_between (anc0_of_child child) (a+u) (by omega) late
    exact ⟨k,hj,bot,direct_peer hs f.gap pt.old hj path,mem,late,
      head_le (fun win => lost (win.cons _))⟩



theorem RisingOutput.motion (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (out : RisingOutput M rk (d+s) (d+t+1) a u n z' q)
    (row : MatchedRow M (d+s) (d+t+1) a u q e A D' F') :
    Anc0 M (d+s+e) (d+s+u) ∨
      (valuation (M.take (d+t+1))).o (d+s+e) < (valuation M).o (a+e) := by
  by_cases active : Anc0 M (d+s+e) (d+s+u)
  · exact .inl active
  right
  apply (head_le (row.cancel out.lose)).lt_of_ne
  intro tie
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := pt.old
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨j',leaf,bot,ch,mem,late,bound⟩ := out.edge H.std hv f cur pt row active tie
  obtain ⟨b,gd,_,lo,gt⟩ := CountedSpan.grand_guard H hv ht h hh ctx rise eq last v gap slot cnt
    cur.target cur.path pt.child pt.old top leaf bot ch
  have rank := (rank_at_child h out.seen).trans (cur.smaller.trans_le (last.path.move last.toVisit).rank)
  have sm := out.gain.small
  obtain ⟨cp,mid,_⟩ := pt.peer H.std f cur
  have sub := le1_par1_up gd (par1_of_child (mem_children_iff.mp cp).2 (by omega)) (mem_children cp).2
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have le := (child_mid H.std ch child late).trans lo
  have := guard_mid_le gd
  have upper := child_ceiling H h hh (fun nn lt => ctx.prior nn (lt.trans rank)) sub child
    ((h.rank _ kl).1.trans rk') sm (by omega) le
  have st' := Sibling.take (i:=d+t+1) H.std
  apply bound.not_gt
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st'.1 st'.2) (hv _ f.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt gt))

#print axioms RisingOutput.motion
#print axioms RisingOutput.edge
#print axioms RisingOutput.row
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

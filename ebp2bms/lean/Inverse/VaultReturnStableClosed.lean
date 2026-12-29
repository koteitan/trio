import Inverse.VaultReturnHeartDepth

/-! # A closed low summand forces the first difference outside its parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}

variable {L P : List T} {w E : T} {l : Nat} {D F : List Nat}

theorem StableTail.next (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (ne : F ≠ []) (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    Anc0 M (x+l) (x+u) ∨
    ∃ k, x+u ∈ children M (x+m) ∧ entry M 2 (x+u) = 0 ∧
      a+u ∈ children M (a+m) ∧ k ∈ CL M (a+m) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have lc : x+l ∈ CL (M.take (x+u)) (x+m) := by simp [ea]
  have rc : a+l ∈ CL (M.take (a+u)) (a+m) := by simp [er]
  have top := (f.source.high _ f.left (by omega)).2
  have top' := (f.target.high _ (cl_mem_children f.right) (by omega)).2
  obtain ⟨lc',ll,zl⟩ := old_zero hs top lc
  obtain ⟨rc',rl,zr⟩ := old_zero hs top' rc
  obtain ⟨k,R,rfl⟩ := List.exists_cons_of_ne_nil ne
  have mem : k ∈ CL M (a+m) := by simp [ef]
  have child := cl_mem_children mem
  have late : a+u ≤ k := by
    by_contra! early
    have zero := nonbump_zero hs top' child
      (show Counted M (a+m) k from of_decide_eq_true (List.mem_filter.mp mem).2).1
    have old := zero_take child zero early
    rw [er] at old
    have ord := cl_sorted M (a+m)
    rw [ef,← List.singleton_append (x:=a+l),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
  have path := anc_between (anc0_of_child child) (a+u) (by omega) late
  have anc := high_ancestor f.gap f.inside path
  obtain ⟨j,hj,sub⟩ := child_toward anc (by omega) (by omega)
  have le : x+l ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc' lt.ne (anc_between sub _ lt.le (by omega))
  have bot := zero_after hs top lc' zl hj le
  rcases sub.le.lt_or_eq with lt|e
  · obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+l := by simpa using congrArg List.getLast? (eb.symm.trans ea)
    exact .inl (ex ▸ sub)
  subst j
  have ch : a+u ∈ children M (a+m) := by
    obtain ⟨q,hq,hpath⟩ := child_toward path (by omega) al
    have X := (sInvXJ_std hs.1 hs.2).1
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    have := X.r0p _ _ (mem_children_iff.mp hq).2
    have := f.gap.same.depth f.inside
    have drop := f.gap.drop
    rw [entry_col M (a+u)] at drop
    simp only [TRIO.collt,heartCol] at drop
    obtain rfl : q = a+u := by
      by_contra hn
      have := anc0_e0_lt hpath hn
      omega
    exact hq
  refine .inr ⟨k,hj,bot,ch,mem,late,?_⟩
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u+1 ≤ b) f.size.le (x+m)
  rw [cl_snoc hs hv hj (zero_take hj bot (by omega)),ea,List.append_assoc,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] at es
  have ed' := (List.cons.inj (List.append_cancel_left (ed.symm.trans es))).2
  subst D
  exact head_le (y.tail eq)

theorem CountedSpan.exhaust (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (z' : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (closed : ClosedSpan M rk (d+s) (d+t+1) a u l) :
    D = [] ∧ F = [] := by
  have st := z'.stable
  have f := z'.frame
  have y := z'.tail
  have := v.len
  have := v.long
  have path := last.path.move last.toVisit
  have eq' := (closed.equal H hv h hh gap f.before
    (anc_between f.source.path _ (by omega) (by omega)) v.len f.size (path.rank.trans ctx.small.le)
      (fun nn lt => ctx.prior nn (lt.trans_le path.rank))).1
  by_cases empty : F = []
  · refine ⟨?_,empty⟩
    have no := y.tail eq'
    rw [empty,List.map_nil] at no
    cases D with
    | nil => rfl
    | cons d D => exact (no (.inl ⟨_,_,rfl⟩)).elim
  exfalso
  obtain ⟨j',leaf,bot,ch,mem,late,bound⟩ := (y.next H.std hv f empty eq').resolve_left closed.outside
  obtain ⟨b,gd,low,gt⟩ := Broad.StableSlot.leaf_guard H hv ht h hh ctx rise eq last v hz gap slot st f leaf bot ch
  have := slot.inside
  have := v.len
  have := f.size
  have := gap.size
  have top := (f.target.high _ (cl_mem_children slot.second) (by omega)).1
  have rank := (rank_at_child h slot.second).trans_le path.rank
  have sm := rank.trans ctx.small
  have cp := cl_mem_children slot.second
  have sub := le1_par1_up gd (par1_of_child (mem_children_iff.mp cp).2 (by omega)) (mem_children cp).2
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have le := (child_mid H.std ch child late).trans low
  have ba : entry M 1 b ≤ entry M 1 a := by
    by_cases e : b = a
    · rw [e]
    exact ((le1_window gd.2.1 (row_one gd)).mp gd a (row_one gd) (.refl _) (Ne.symm e)).le
  have upper := child_ceiling H h hh (fun nn lt => ctx.prior nn (lt.trans rank)) sub child
    ((h.rank _ kl).1.trans rk') sm (by omega) le
  have st' := Sibling.take (i:=d+t+1) H.std
  apply (bound.not_gt _).elim
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st'.1 st'.2) (hv _ f.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt gt))

theorem StableTail.direct (hs : standard M)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (closed : ClosedSpan M rk x b a u l) (empty : D = []) :
    x+u ∈ children M x := by
  have := f.inside
  have := f.len
  have := f.size
  have := closed.old
  obtain ⟨A,ea,er,ed,_⟩ := y.old
  have top := (f.source.high _ f.left (by omega)).2
  obtain ⟨ch,_,ze⟩ := old_zero hs top (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [ea])
  have := (mem_children ch).1
  have path := anc_between f.source.path (x+u) (by omega) (by omega)
  obtain ⟨j,hj,sub⟩ := child_toward path (by omega) (by omega)
  rcases sub.le.lt_or_eq with lt|rfl
  case inr => exact hj
  have last := (closed.paths f.gap (by omega : l ≤ u-1) (by omega)).1
  have j' : j = x+m := by
    by_contra ne
    rcases anc0_total (anc_between sub (x+(u-1)) (by omega) (by omega))
        ((anc0_of_child ch).trans last) with e|e
    · exact not_anc_sib hj f.left ne e
    exact not_anc_sib f.left hj (Ne.symm ne) e
  subst j
  obtain ⟨e,he,ha⟩ := child_toward sub (by omega) (by omega)
  have le : x+l ≤ e := le_of_not_gt fun lt =>
    not_anc_sib he ch lt.ne (anc_between ha _ lt.le (by omega))
  have bot := zero_after hs top ch ze he le
  have := ha.le
  have mem := zero_take he bot (by omega : e < b)
  rw [ed,empty,← ea] at mem
  have lt := (mem_children (cl_mem_children mem)).2
  rw [List.length_take] at lt
  obtain ⟨B,eb⟩ := last_on_path (zero_take he bot (by omega : e < x+u)) ha
  have ex : e = x+l := by simpa using congrArg List.getLast? (eb.symm.trans ea)
  exact (closed.outside (ex ▸ ha)).elim

#print axioms StableTail.direct
#print axioms StableTail.next
#print axioms CountedSpan.exhaust
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnGrandEdge

/-! # Equality at the high grandchild precludes another child at the cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem StableTail.after_equal (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) (more : F ≠ []) :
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
  obtain ⟨k,R,rfl⟩ := List.exists_cons_of_ne_nil more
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




theorem CountedSpan.no_tie (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (child : d+s+u ∈ children M (d+s+m))
    (tie : (valuation (M.take (d+t+1))).o (d+s+l) = (valuation M).o (a+l)) : False := by
  have f := cnt.frame
  have st := cnt.stable
  have y := cnt.tail
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have := f.inside
  have := f.len
  have := f.size
  have top := (f.source.high _ f.left (by omega)).2
  obtain ⟨lc,ll,lz⟩ := old_zero H.std top (show d+s+l ∈ CL (M.take (d+s+u)) (d+s+m) by simp [ea])
  have bot := zero_after H.std top lc lz child ll.le
  have more : F ≠ [] := by
    intro nil
    have no := y.tail tie
    rw [nil,List.map_nil] at no
    have hd : d+s+u ∈ D := by
      have mem := zero_take child bot f.len
      rw [ed,← List.singleton_append,← List.append_assoc,← ea] at mem
      exact (List.mem_append.mp mem).resolve_left (by
        intro he
        have := (mem_children (cl_mem_children he)).2
        rw [List.length_take] at this;omega)
    obtain ⟨e,R,he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hd)
    rw [he,List.map_cons] at no
    exact no (.inl ⟨_,_,rfl⟩)
  rcases y.after_equal H.std hv f tie more with path|⟨j',leaf,bot,ch,mem,late,bound⟩
  · exact not_anc_sib lc child ll.ne path
  obtain ⟨b,gd,low,gt⟩ := Broad.StableSlot.leaf_guard H hv ht h hh ctx rise eq last v hz gap slot st f leaf bot ch
  have := slot.inside
  have := v.len
  have := f.size
  have := gap.size
  have mid := (f.target.high _ (cl_mem_children slot.second) (by omega)).1
  have path := last.path.move last.toVisit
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



theorem child_of_grand (hs : standard M) (zero : entry M 2 i = 0)
    (path : Anc0 M i (i+1)) (hl : i+1 < M.length) : i+1 ∈ CL M i := by
  obtain ⟨c,hc,sub⟩ := child_toward path (by omega) hl
  have := sub.le
  have := (mem_children hc).1
  obtain rfl : c = i+1 := by omega
  by_cases hi : entry M 1 i < entry M 1 (i+1)
  · obtain ⟨R,e⟩ := first_counted hs hc hi
    simp [e]
  have lev : Level M i := ⟨zero,fun k hk =>
    (child_mid hs hc hk (mem_children hk).1).trans (le_of_not_gt hi)⟩
  exact List.mem_filter.mpr ⟨hc,decide_eq_true (counted_zero (lev.child_zero hs hc))⟩


#print axioms CountedSpan.no_tie
#print axioms child_of_grand
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

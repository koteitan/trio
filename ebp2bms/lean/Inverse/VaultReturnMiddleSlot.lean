import Inverse.VaultReturnBranchSlot

/-! # When only the argument moves, both aligned terms have to move -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w : T}

structure MiddleSlot (M : Mat) (x b i k a u m : Nat) (P : List T) (w : T) : Prop where
  pos : 0 < m
  inside : m < u
  earlier : i+m < k
  left : ∃ A, CL (M.take (x+u)) x = A ++ [x+m] ∧ A.length = P.length
  right : ∃ D, CL (M.take (i+u)) i = D ++ [i+m] ∧ D.length = P.length
  counted : i+m ∈ CL M i
  nonempty : ∃ l ∈ CL (M.take (i+u)) (i+m), entry M 2 l = 0
  target : w = (valuation (M.take b)).o (x+m)
  level : (valuation (M.take b)).v (x+m) = (valuation (M.take (i+u))).v (i+m)
  above : (valuation M).v a < (valuation (M.take (i+u))).v (i+m)
  low : (valuation M).o (i+m) < w
  old : (valuation (M.take (i+u))).o (i+m) < w
  big : w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o (i+m))
  leftMove : sh ((valuation (M.take b)).v x) ((valuation M).v a) w ≠ w
  rightMove : sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o (i+m)) ≠
    (valuation (M.take (i+u))).o (i+m)

theorem MiddleCut.align (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (bad : MiddleCut M i k a u P w) :
    ∃ m, MiddleSlot M (d+s) (d+t+1) i k a u m P w := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := last.heart.before
  have := v.finish.size
  have := v.long
  have := v.len
  have := ctx.within
  have hl : d+t+1 < M.length := by omega
  have il : i+u < M.length := by omega
  have hy : j+s < M.length := by omega
  obtain ⟨D,e,he,dl,ck,lo,low,big,level,l,hm,_,zero,_⟩ := bad.middle
  obtain ⟨S,full⟩ := (last.path.move last.toVisit).sublist
  rw [List.append_assoc,List.singleton_append] at full
  obtain ⟨m,A,pos,inside,rfl,al,la,target,copy⟩ :=
    aligned_last H.std hv v.start v.len.le hl.le il.le (by omega) v.prior he full dl
  obtain ⟨R,er,_⟩ := extend H.std hv il.le he
  have mem : i+m ∈ CL M i := by simp [er]
  obtain ⟨e,T',drop,lt,_⟩ := last.drop
  rw [Divergence.kids,er,List.map_append,List.map_cons] at drop
  have small := (prefix_slot drop (by simpa using dl)).2.trans_lt lt
  have st := Sibling.take (i:=d+t+1) H.std
  rw [target,o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1
    (by rw [List.length_take];omega : d+s+m < (M.take (d+t+1)).length),lev_psi] at level
  refine ⟨m,pos,inside,ck,⟨A,al,la⟩,⟨D,he,dl⟩,mem,⟨l,hm,zero⟩,target,level,lo,small,
    low,big,?_,(low.trans_le big).ne'⟩
  have ov := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have sm := last.path.rank.trans_lt ctx.small
  have hi := last.heart.before.trans last.size
  have oi := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have oa := h.sub _ last.size ((h.rank _ last.size).1.trans (last.smaller.trans sm))
  have ge := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have ot := (hv _ (by omega : d+s+u < M.length)).1.1.ot_o (d+s+m) (by rw [List.length_take];omega)
  have ow := (last.sorted.1 w (by simp)).1
  rw [copy,join_sh ov oi ge ot] at big
  rw [copy] at low
  rw [← eq]
  intro same
  exact big.not_gt ((sh_lt_sh ov oa v.finish.ge ot ow ((le_sh ov oi ge ot).trans_lt low)).trans_eq same)



def ExitMove (N : Mat) (i d : Nat) (U : T) :=
  ∃ c, BranchExit N i d c ∧ shf ((valuation N).v i) U ((valuation N).v c) ≠ (valuation N).v c

theorem MiddleSlot.exits (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (f : MiddleSlot M (d+s) (d+t+1) i k a u m P w) :
    ExitMove (M.take (d+t+1)) (d+s) (d+s+m) ((valuation M).v a) ∧
    ExitMove (M.take (i+u)) i (i+m) ((valuation M).v a) := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := last.heart.before
  have := v.finish.size
  have := v.long
  have := v.len
  have := ctx.within
  have := f.pos
  have := f.inside
  have hl : d+t+1 < M.length := by omega
  have il : i+u < M.length := by omega
  have st := Sibling.take (i:=d+t+1) H.std
  have old := Sibling.take (i:=i+u) H.std
  have good := (hv _ il).1.1
  have br := v.source.take (by omega : i+u-1 < i+u)
  have ch := cl_mem_children f.counted
  have child : i+m ∈ children (M.take (i+u)) i := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have sm := last.path.rank.trans_lt ctx.small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have abs : Absorbs ((valuation M).v i) ((valuation M).v a) := by
    have le := last.ge
    rw [last.value] at le ⊢
    rcases child_increment H h hh (fun nn h' => ctx.prior nn (h'.trans_le last.path.rank))
        sm last.heart.zero last.child le with eq|⟨S,eq⟩
    · rw [eq];exact fun _ _ _ => rfl
    rw [eq];exact fun _ _ h' => add_omega_absorb h'
  constructor
  · have all := last.path.move last.toVisit
    have ab := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
    have gt := ((last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1.trans_lt lt)
    rw [eq] at ab gt
    have left := (v.start.child_iff H.std (by omega) il.le f.inside).mpr ch
    apply branch_shift_exit st (prior_part hv _) (hv _ hl).1.1
      ((rise.branch H.std hz).take (by omega : d+t < d+t+1)) (by rw [List.length_take];omega)
      (by rw [entry_take M 2 (by omega),(g.same s ctx.within).2.2,rise.bottom])
      (by rw [children_take,List.mem_filter];exact ⟨left,decide_eq_true (by omega)⟩)
      vu gt ab (by rw [f.level];exact f.above) _ (by rw [← f.target];exact f.leftMove)
    rw [← f.target,f.level]
    intro e
    have low := f.old
    rw [e,o_cl_eq (consistent old.1 old.2) good (mem_children child).2] at low
    exact low.not_ge (psi_le_psi_arg (z_le _))
  obtain ⟨mid,top⟩ := br.high _ child (by omega)
  have root := read_prefix H.std hv (by omega : i+m < i+u) (mem_children child).1 il.le
    (.inl (par1_of_child (mem_children_iff.mp child).2 (by omega)))
  have zero : entry (M.take (i+u)) 2 i = 0 := by rw [entry_take M 2 (by omega),last.heart.zero]
  apply br.exit old good (by rw [List.length_take];omega) zero child vu (by rwa [root])
    _ (by rw [root];exact f.rightMove)
  apply fixed_index old (prior_part hv _) good zero child (by omega) top _
    vu (by rwa [root]) (by rwa [root]) f.above
  intro e
  obtain ⟨l,hm,bot⟩ := f.nonempty
  have := (mem_children (cl_mem_children hm)).2
  rw [List.length_take] at this
  have ne := e2_of_col (bump_of_topped old (cl_mem_children hm) e)
  rw [entry_take M 2 (by omega),bot] at ne
  contradiction

#print axioms MiddleSlot.exits
#print axioms MiddleCut.align
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

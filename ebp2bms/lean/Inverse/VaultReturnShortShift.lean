import Inverse.VaultReturnLocalGrow

/-! # Recover the fixed index and the shifted inequality in the left prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L B : List T} {w : T} {l : Nat}

theorem MiddleSlot.copy (f : MiddleSlot M x b i k a u m P w) (v : FinalReplay M x y b i a r u P) :
    (valuation (M.take (i+u))).o (i+m) =
      sh ((valuation M).v y) ((valuation M).v i) ((valuation (M.take (x+u))).o (x+m)) := by
  obtain ⟨A,he,_⟩ := f.left
  obtain ⟨D,hd,_⟩ := f.right
  have eq := v.prior u v.finish.pos le_rfl
  rw [Divergence.kids,Divergence.kids,he,hd,List.map_append,List.map_singleton,
    List.map_append,List.map_singleton,List.map_append,List.map_singleton] at eq
  simpa using congrArg List.getLast? eq

theorem MiddleSlot.open_left (hs : standard M) (hv : Prior M) (f : MiddleSlot M x b i k a u m P w)
    (v : FinalReplay M x y b i a r u P) (bl : b < M.length) (il : i+u < M.length) :
    topped (M.take (x+u)) (x+m) ≠ true := by
  intro top
  have := v.len
  have := f.inside
  have st := Sibling.take (i:=x+u) hs
  have old := Sibling.take (i:=i+u) hs
  have good := (hv _ il).1.1
  have hl : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have e := f.copy v
  rw [o_cl_eq (consistent st.1 st.2) (hv _ (by omega)).1.1 hl,
    Walk.empty (sInvXJ_std st.1 st.2).1.toSInv hl top,
    o_cl_eq (consistent old.1 old.2) good (by rw [List.length_take];omega :
      i+m < (M.take (i+u)).length)] at e
  obtain ⟨l,hm,_⟩ := f.nonempty
  have floor := counted_floor (consistent old.1 old.2) good hm
  have gt := (show z < Om ((valuation (M.take (i+u))).v l) from z_lt_psi _ _ _).trans_le floor
  by_cases h : (valuation M).v y < (valuation (M.take (x+u))).v (x+m)
  · rw [sh_psi_gt h] at e
    exact gt.ne' ((psi.inj e).2.1.trans sh_z)
  rw [sh_psi_le h] at e
  exact gt.ne' (psi.inj e).2.1

theorem MiddleSlot.short (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n) (hy : y < M.length)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (f : MiddleSlot M x b i k a u m P w) (bl : b < M.length)
    (eq : (valuation M).v y = (valuation (M.take b)).v x)
    (ge : (valuation M).v y ≤ (valuation M).v i)
    (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (ab : Absorbs ((valuation M).v y) ((valuation M).v a)) :
    ∃ e, BranchExit (M.take (x+u)) x (x+m) e ∧
      (valuation (M.take b)).v e ≤ shf ((valuation M).v y) ((valuation M).v a)
        ((valuation (M.take (x+u))).v e) := by
  have hs := H.std
  have := v.finish.size
  have := last.heart.before
  have := f.inside
  have := v.len
  have il : i+u < M.length := by omega
  have xl : x+u < M.length := by omega
  have valid := (hv _ xl).1.1
  have st := Sibling.take (i:=x+u) hs
  have open' := f.open_left hs hv v bl il
  have sm := last.path.rank.trans_lt hr
  have si := (h.rank _ (last.heart.before.trans last.size)).1.trans sm
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have ov := h.sub _ hy ((h.rank _ hy).1.trans hr)
  have oi := h.sub _ (by omega) si
  have oa := h.sub _ last.size sa
  have lt := ge.trans_lt (strict_guard h last.heart.guard last.heart.before.ne' sa)
  have len : x+u < (M.take b).length := by rw [List.length_take];omega
  have take : (M.take b).take (x+u) = M.take (x+u) := by rw [List.take_take,min_eq_left v.len.le]
  obtain ⟨A,he,_⟩ := f.left
  have ch := cl_mem_children (show x+m ∈ CL (M.take (x+u)) x by simp [he])
  have ch' := ch
  rw [children_take,List.mem_filter] at ch'
  obtain ⟨mid,top⟩ := br.high _ ch'.1 (by omega)
  have eqv := frozen (Sibling.take hs) (prior_part hv b) (by omega : x+m < x+u) len.le
    (by rw [take];exact open')
  rw [take] at eqv
  have root : (valuation (M.take (x+u))).v x = (valuation M).v y := by
    rw [eq]
    rw [← take] at he ⊢
    exact (extend (Sibling.take hs) (prior_part hv b) len.le he).choose_spec.2.2.symm
  have z' : entry (M.take (x+u)) 2 x = 0 := by rw [entry_take M 2 (by omega),zero]
  have fix := fixed_index st (prior_part hv _) valid z' ch
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) open' oa (by rwa [root]) (by rwa [root])
    (by rw [eqv,f.level];exact f.above)
  have branch : HighBranch (M.take (x+u)) x (x+u-1) := by
    apply HighBranch.take _ (by omega)
    exact ⟨anc_between br.path _ (by omega) (by omega),fun _ hc l => br.high _ hc (by omega)⟩
  have ot := valid.ot_o _ (mem_children ch).2
  have big := f.big
  rw [f.copy v,join_sh ov oi ge ot] at big
  have small := (le_sh ov oi ge ot).trans_lt ((f.copy v).symm.trans_lt f.old)
  have hl : (valuation (M.take (x+u))).o (x+m) ≠
      sh ((valuation M).v y) ((valuation M).v a) ((valuation (M.take (x+u))).o (x+m)) :=
    (small.trans_le big).ne
  have fail : ¬ ShiftGrows (M.take b) (x+u) ((valuation M).v y) ((valuation M).v a) (x+m) := by
    unfold ShiftGrows
    rw [take,← f.target]
    exact not_or.mpr ⟨Ne.symm hl,big.not_gt⟩
  rw [← root,← take] at fail ⊢
  apply grow_exit (x:=x+u-1) (Sibling.take hs) (prior_part hv b) (hv _ bl).1.1 len
    (by rw [take];exact branch) (by rw [take,List.length_take];omega) (by rwa [take])
    (by rwa [take]) oa (by rwa [take,root]) (by rwa [take]) fail



theorem ExitPair.upper (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (f : MiddleSlot M (d+s) (d+t+1) i k a u m P w)
    (pair : ExitPair M (d+s) (d+t+1) i a u m q l) :
    (valuation (M.take (d+t+1))).v (d+s+q) ≤
      shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q)) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.finish.size
  have := last.heart.before
  have := v.long
  have bl : d+t+1 < M.length := by omega
  have il : i+u ≤ M.length := by omega
  have hy : j+s < M.length := by omega
  have ge := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have ab := ((last.path.move last.toVisit).absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  obtain ⟨e,left,big⟩ := f.short H hv h ctx.small hy last v bl eq ge (rise.branch H.std hz)
    ((g.same s ctx.within).2.2.trans rise.bottom) ab
  obtain ⟨lo,hi,_,_,_,_⟩ := left.span
  obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ e)
  obtain ⟨_,_,ord,same⟩ := exit_offsets v.start le_rfl (by omega) il left pair.right
  obtain rfl : q = l' := by
    by_cases lt : q+1 < u
    · exact same lt
    omega
  have sm := last.path.rank.trans_lt ctx.small
  have oi := h.sub _ (last.heart.before.trans last.size) ((h.rank _ (last.heart.before.trans last.size)).1.trans sm)
  have ov := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have par := (pair.left_par H.std v bl.le il).1
  have gd := le1_par1_up (le1_self (by omega)) par (by omega : d+s+q < M.length)
  have st := Sibling.take (i:=d+s+u) H.std
  have valid := (hv _ (by omega : d+s+u < M.length)).1.1
  have gt := v_par1_lt (consistent st.1 st.2) valid (Classical.choose_spec (rk_std st.1 st.2))
    _ _ _ le_rfl left.size (by have := par1_entry_lt left.par;omega) left.par
  have := rise.late
  have cur := high_read H.std hv (by omega : d+s+u ≤ M.length) v.long
    (first_child rise.child) (by have := ((rise.branch H.std hz).high _ (first_child rise.child) (by omega)).1;omega)
  have full := high_read H.std hv (by omega : d+s+(t+1-s) ≤ M.length) (by omega)
    (first_child rise.child) (by have := ((rise.branch H.std hz).high _ (first_child rise.child) (by omega)).1;omega)
  rw [show d+s+(t+1-s) = d+t+1 by omega] at full
  rw [cur,← full,← eq] at gt
  rw [last.path.index H.std hv h g rise ctx.small v.start il v.long pair.inside gd gt.le,
    join_shf ov oi ge (valid.ot_v _ left.size)]
  exact big

#print axioms ExitPair.upper
#print axioms MiddleSlot.short
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLeafSource

/-! # Every new direct child with bottom zero yields a strict bound on the entire new right suffix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T}

set_option maxHeartbeats 1200000 in
theorem StableSlot.leaf_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (st : StableSlot M (d+s) (d+t+1) i k a u m)
    (f : StableFrame M (d+s) (d+t+1) a (r+1) u m)
    (leaf : d+s+u ∈ children M (d+s+m)) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+m)) :
    ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have := v.long
  have hy : j+s < M.length := by omega
  have hl : d+t+1 < M.length := by omega
  have all := last.path.move last.toVisit
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have ci := f.left
  obtain ⟨hm,top⟩ := f.source.high _ ci (by omega)
  have le := X.loc.2.1 _ _ top leaf
  have left : entry M 0 (d+s+u) = entry M 0 (d+s) + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp leaf).2,X.r0p _ _ (mem_children_iff.mp ci).2]
  have dep : entry M 0 (a+u) = entry M 0 a + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp ch).2,X.r0p _ _ (mem_children_iff.mp (cl_mem_children f.right)).2]
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  have dp := v.finish.depth
  simp only [TRIO.collt] at dr
  by_cases low : entry M 1 (a+u) < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp leaf).2
    have qx := anc0_par qm (by intro e;subst q;omega) (mem_children_iff.mp ci).2
    have big := strict_ancestor H.std hv v.len hl hp
    have ll : d+s+u < M.length := by omega
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have gd := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((anc0_of_child ci).trans (anc0_of_child leaf))) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ gd
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+u) := by
    by_contra ng
    rw [if_neg ng] at dr
    omega
  have high := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have mid : entry M 1 (d+s+u) = entry M 1 (d+s)+1 := by omega
  have high : entry M 1 (d+s) < entry M 1 (a+u) := by omega
  have leaf' : HighLeaf M (d+s) (d+s+m) (d+s+u) := ⟨ci,by omega,hm,top,leaf,bot,le⟩
  obtain ⟨i',k',a',q,D,P',w',r',t',path,step,tail,replay,long,bound⟩ :=
    all.origin H.std hv h g rise ctx.small left mid bot v.finish.toFit gap.size dep high
  obtain ⟨_,_,actual,short⟩ := path.replay H.std hv h g rise ctx.small
  have := actual.toFit.maximal replay.same replay.size
  have wide : d+s+u+1 < d+t+1 := by omega
  have sm := path.rank.trans_lt ctx.small
  have sm' := step.smaller.trans sm
  have prior : Before M p rk (rk true i') := fun nn h' => ctx.prior nn (h'.trans_le path.rank)
  have pre : Before M p rk (rk true a') := fun nn h' => prior nn (h'.trans step.smaller)
  obtain ⟨e,he,em,ev⟩ := tail.guard_from (le1_self step.size)
  refine ⟨e,he,bound.trans_eq em.symm,?_⟩
  rw [ev]
  by_contra! le
  have sub := (tail.absorbs H h hh pre sm' step.next.bottom).2.1.trans_lt st.above
  obtain ⟨A,row⟩ := slot.left
  obtain ⟨B,full⟩ := (path.move step).sublist
  have := replay.size
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have hi : i' < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have len := step.bound H.std hv replay v.finish.pos long.le v.len.le hl.le base ot path
  rw [Divergence.kids,row,List.length_map,List.length_append,List.length_singleton] at len
  obtain ⟨head,target⟩ := leaf'.target H hv ht zero mid (by simpa using rise.branch H.std hz)
    wide hl le sub full (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above row (by omega)
  obtain ⟨D',ed,dl,opening,shift⟩ := replay.leaf_source H.std hv leaf' long mid row
  have hp := par1_of_child (mem_children_iff.mp ci).2 (show entry M 1 (d+s) < entry M 1 (d+s+m) by omega)
  have full' := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ci).1 hl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+(u+1)) (mem_children ci).1 (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full',← eq] at root
  have copy := path.branchStep H.std hv h g rise ctx.small (r:=r')
    (fun _ h' => replay.same _ (by omega)) (by omega) (by omega) root
  apply step.leaf_conflict H hv ht h hh prior sm leaf' zero mid f.source wide hl opening shift ed
    (dl.trans head) sub le target _ copy base replay.ge
  have stable := st.short
  have guard := le1_par1_up (le1_self (by omega : d+s < M.length))
    (par1_of_child (mem_children_iff.mp ci).2 (by omega)) (mem_children ci).2
  have valid := (hv _ hl).1.1.ot_v (d+s+m) (by rw [List.length_take];omega)
  have hlt := (replay.ge.trans step.ge).trans_lt sub
  rw [path.index H.std hv h g rise ctx.small (r:=r') (fun _ h' => replay.same _ (by omega))
    (by omega) v.long (by omega) guard (by rw [stable];exact hlt.le),stable]
  exact le_shf_self base ot replay.ge valid hlt.le





#print axioms StableSlot.leaf_guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

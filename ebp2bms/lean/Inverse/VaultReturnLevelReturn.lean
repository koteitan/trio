import Inverse.VaultReturnRaisedWindow

/-! # New children after a drop in the middle row

A child at the same middle level as its parent has subscript at
most the parent's even when some earlier children have bottom one.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem same_level_bound (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (hz₀ : entry M 2 d = 0) (h₂ : entry M 2 k = 0) (hl : entry M 1 k = entry M 1 d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i) :
    (valuation M).v k ≤ (valuation M).v d := by
  have hg := le1_self ((mem_children hc).1.trans (mem_children hc).2)
  have hmd := middle_ancestor hg
  have hm := (guard_rank h.rank hg).trans_lt ((h.rank d hg.2.1).1.trans hrq)
  have above (g) (ha : Anc0 M g k) (hne : g ≠ k) (he : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g d := earlier_of_guard hg
        (anc0_par ha hne (mem_children_iff.mp hc).2) (he.trans_eq hl)
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hmk := hmd.trans (anc0_of_child hc)
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt (valuation M) (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      have ha' := above b ha.above ha.earlier.ne hb'.le
      have nh : ¬ (d ∈ children M b ∧ col M d = bump M b) := by
        intro nh
        have := e2_of_col nh.2
        omega
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have eq := ha.eq.symm.trans ha.shape
      have := e1_of_col eq
      have := e2_of_col eq
      have := X.z2 (k+1)
      have := par1_entry_lt ha.par
      have := ha.earlier
      have nn : Neighbors M u b (k+1) :=
        ⟨ha.left,ha.right,by omega,ha.next,ha.eq,by omega,by omega⟩
      have small := (((h.rank k hk).2.2 hz).2.1 h₂ _ hu).trans hrk
      have := H.len
      have hg := (grow H h hh (by omega : b < p)).2 (oldrank.trans_lt hm)
      rw [upgraded h hk hr hz h₂ hu]
      exact ((ih nn small).trans hg).trans (spine'.2 hm)
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk d
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm

theorem Stage.lower_tail (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (hz : entry M 2 (j+s) = 0) (hk : k ∈ CL M (j+s))
    (hl : entry M 1 k ≤ entry M 1 (j+s)) :
    (valuation M).v k ≤ (valuation M).v (j+s) := by
  have hm := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := (h.rank _ ((mem_children hm).1.trans (mem_children hm).2)).2.1 _ hm cnt.1 cnt.2
  have hv := (h.rank _ (mem_children hm).2).1.trans hr
  have hk' : entry M 2 k = 0 := of_not_not fun hn => hl.not_gt (row_two H.std hk hn)
  rcases lt_or_eq_of_le hl with lt|eq
  · exact (child_below_parent H h hh ctx.prior hm hv ctx.small lt).le
  exact same_level_bound H h hh ctx.prior hz hk' eq hm hv ctx.small

theorem OutputFailure.new_zero (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s)
    (ha : d+t ∈ children M (d+s)) (hz : entry M 2 (d+t) = 0)
    (fresh : Fresh M d j t s) :
    ∃ k, j+t ≤ k ∧ Echo M d j t s k := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have z0 := (bad.first H hv h hh ctx sharp).1
  have mid := (bad.rise H hv h hh ctx sharp ha (.refl _)).1
  have hcnt := zero_take ha hz (by omega : d+t < d+t+1)
  have hu := bad.direct_right H hv h hh ctx ha hcnt
  obtain ⟨b,hb⟩ := ctx.successor H hv bad hcnt hz (by omega)
  obtain ⟨P,R,left,right,all⟩ := Chain.fresh_lists H.std hv g ctx.within hcnt hu fresh
  rw [hb] at left
  by_contra! no
  apply bad.unsplit
  refine ⟨P,[],R,_,b,left,right,?_⟩
  intro a y hy
  obtain ⟨k,hk,hle,he⟩ := all _ hy
  have hm := cl_mem_children hk
  have hl := (mem_children hm).2
  have hlow := RowCut.new_low H.std g ctx.within ha hz hm hle
  have := (g.same s ctx.within).2.1
  have hle' := ctx.lower_tail H h hh z0 hk (by omega)
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := (h.rank _ ((mem_children hm).1.trans hl)).2.1 _ hm cnt.1 cnt.2
  have ho := (output h hh hl (hr.trans ctx.small)).1
  rw [← he] at ho
  obtain ⟨ea,ey,_⟩ := psi.inj ho
  have le := ea.trans_le hle'
  refine ⟨psi_lt_psi_z_iff.mpr (.inl (lt_succ_iff.mpr le)),?_⟩
  intro big ge _
  obtain rfl := le_antisymm ge le
  by_contra! rev
  apply no k hle
  apply ctx.echo H h hh hk ea.symm
  · intro hem
    rw [hem] at ey
    exact ((z_le _).trans_lt big).ne ey.symm
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have size : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons valid size
  rw [left] at row
  have ht := row.1 _ (List.mem_append_right _ List.mem_cons_self)
  rw [← he,o_cl_eq cons valid size,← bad.equal]
  apply psi_le_psi_arg
  change spArg ((valuation M).v (j+s)) z (sumN (kids (M.take (d+t+1)) (d+s))) ≤ y
  rw [left,(row_append (a:=(valuation M).v (j+s)) row).2,sumN_single ht.1]
  exact rev

/-- In the remaining last-position rewrite the return must cross
the step of the previous child, before the new leaf is added. -/
def EarlierStep (M : Mat) (d j t s k : Nat) :=
  ∃ P : List T, ∃ w b y : T,
    P.length + 1 = (CL (M.take (j+t)) (j+s)).length ∧
    kids (M.take (d+t+1)) (d+s) =
      P ++ [psi w b z,(valuation (M.take (d+t+1))).o (d+t)] ∧
    (valuation M).o k = psi ((valuation M).v (j+s)) y z ∧
    (valuation M).v (j+s) < w ∧
    spArg ((valuation M).v (j+s)) z (sumN P) < y ∧
    step ((valuation M).v (j+s)) (spArg ((valuation M).v (j+s)) z (sumN P)) w b z ≤ y

theorem OutputFailure.zero_return (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s)
    (hc : c ∈ children M (d+s)) (path : Anc0 M c (d+t)) (hz : entry M 2 c = 0) :
    ∃ k, j+t ≤ k ∧ k ∈ CL M (j+s) ∧ entry M 1 k = entry M 1 (j+s) ∧
      entry M 2 k = 0 ∧ (valuation M).v k = (valuation M).v (j+s) ∧ CL M k ≠ [] ∧
      ((valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o k ∨
        c = d+t ∧ EarlierStep M d j t s k) := by
  suffices (∃ k, j+t ≤ k ∧ Echo M d j t s k) ∨
      (∃ k, j+t ≤ k ∧ k ∈ CL M (j+s) ∧ entry M 1 k = entry M 1 (j+s) ∧
        entry M 2 k = 0 ∧ (valuation M).v k = (valuation M).v (j+s) ∧ CL M k ≠ [] ∧
        c = d+t ∧ EarlierStep M d j t s k) by
    rcases this with ⟨k,hk,e⟩|⟨k,hk,hm,eq,hz,ev,hn,ht⟩
    · exact ⟨k,hk,e.child,e.same,e.zero,e.index,e.branch,.inl e.reaches⟩
    exact ⟨k,hk,hm,eq,hz,ev,hn,.inr ht⟩
  rcases lt_or_eq_of_le path.le with lt|eq
  · exact .inl (bad.old_zero H hv h hh ctx sharp hc path hz lt)
  subst c
  by_cases hf : Fresh M d j t s
  · exact .inl (bad.new_zero H hv h hh ctx sharp hc hz hf)
  right
  have hcnt := zero_take hc hz (by omega : d+t < d+t+1)
  have hu := bad.direct_right H hv h hh ctx hc hcnt
  have hs := cl_snoc H.std hv hc hcnt
  have hz₀ := (bad.first H hv h hh ctx sharp).1
  have mid := (bad.rise H hv h hh ctx sharp hc path).1
  have := (ctx.window.same s ctx.within).2.1
  rcases bad.rows with e|need
  · exfalso
    apply hf
    unfold Fresh
    rw [← e]
    exact ⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,
      [(valuation (M.take (d+t+1))).o (d+t)],[(valuation (M.take (d+t+1))).o (d+t)],by rw [List.length_map,ctx.window.cl_length ctx.within],
      by rw [Divergence.kids,hs,List.map_append,List.map_singleton],
      by rw [Divergence.kids,hs,List.map_append,List.map_singleton],List.cons_ne_nil _ _⟩
  cases need with
  | fresh P l r x sz hL hR => exact (hf ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩).elim
  | rewrite P l r x w b a y sz hL hR _ hm hy' hsub hlt big =>
    rcases List.mem_cons.mp hm with e|he
    · subst x
      exact (Stage.old_trigger H hv h hh ctx hu sz hL hR ((z_le _).trans_lt hy') hlt).elim
    obtain ⟨K,hK,hk⟩ := cl_tail H.std hv hu
    have er := congrArg (List.drop (P.length+1)) hR
    unfold Divergence.kids at er
    rw [show P ++ x::r = (P ++ [x]) ++ r by simp,
      show P.length+1 = (P ++ [x]).length by simp,List.drop_left,List.length_append,List.length_singleton,
      hK,List.map_append,show P.length+1 = ((CL (M.take (j+t)) (j+s)).map (valuation M).o).length by
        rw [List.length_map,sz],List.drop_left] at er
    rw [← er] at he
    obtain ⟨k,hle,e⟩ := List.mem_map.mp he
    have hc' : k ∈ CL M (j+s) := by rw [hK];exact List.mem_append_right _ hle
    have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hc').2
    have hr := (h.rank _ ((mem_children hu).1.trans ctx.window.size)).2.1 _ (cl_mem_children hc') cnt.1 cnt.2
    have ho := (output h hh (mem_children (cl_mem_children hc')).2 (hr.trans ctx.small)).1
    rw [e] at ho
    obtain ⟨ea,ey,_⟩ := psi.inj ho
    have hm := cl_mem_children hc'
    have low := RowCut.new_low H.std ctx.window ctx.within hc hz hm (hk _ hle)
    have hlow : entry M 1 k ≤ entry M 1 (j+s) := by omega
    have vk := ctx.lower_tail H h hh hz₀ hc' hlow
    have eq := le_antisymm (ea.trans_le vk) hsub
    rw [eq] at ea e hlt
    have eq1 := hlow.antisymm (le_of_not_gt fun lt =>
      (child_below_parent H h hh ctx.prior hm ((h.rank _ (mem_children hm).2).1.trans hr)
        ctx.small lt).ne ea.symm)
    refine ⟨k,hk _ hle,hc',eq1,of_not_not fun hn => hlow.not_gt (row_two H.std hc' hn),
      ea.symm,?_,rfl,P,w,b,y,sz,?_,e,hlt,hy',big⟩
    · intro he
      rw [he] at ey
      exact ((z_le _).trans_lt hy').ne ey.symm
    have eh := congrArg (List.drop (P.length+1)) hL
    unfold Divergence.kids at eh
    rw [hs,List.map_append,List.map_singleton,show P ++ psi w b z :: l = (P ++ [psi w b z]) ++ l by simp,
      show P.length+1 = (P ++ [psi w b z]).length by simp,List.drop_left,
      List.length_append,List.length_singleton,sz,ctx.window.cl_length ctx.within,
      ← List.length_map (f:=(valuation (M.take (d+t+1))).o),List.drop_left] at eh
    rwa [eh]

#print axioms OutputFailure.new_zero
#print axioms OutputFailure.zero_return
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

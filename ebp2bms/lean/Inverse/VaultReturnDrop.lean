import Inverse.VaultReturnEmpty

/-! # Strict decrease of the first grandchild's middle entry

Use the middle parent of the left grandchild as a bound for all
subscripts on the right. It lies on the common part of the paths.
The rank induction also covers an upgrade leaving the right subtree.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Relay
open T Forest V3Main.SeedPF ACpF
open Principal (standard)
variable {M : Mat} {d i j p n k c m x q : Nat} {rk : Bool → Nat → Nat}

theorem guard_rank (h : Rk M rk) (hg : TRIO.le1 M m i) : rk false m ≤ rk false i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i = m
    · rw [he]
    obtain ⟨b,hb,ha⟩ := le1_par1_down hg he
    have hn : entry M 1 i ≠ 0 := by have := par1_entry_lt hb;omega
    exact (ih b (par_lt _ _ _ _ hb) ha).trans (((h _ hg.2.1).2.2 hn).1 b hb).le

/-- Bound a low grandchild by a common ancestor m. Any ancestor
at most as high as k in the middle row must lie at or above m. -/
theorem ceiling (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk false q))
    (hm : rk false m < rk true i) (hmd : Anc0 M m d)
    (he : col M d = bump M q) (hc : k ∈ children M d)
    (hrk : rk false k < rk false q) (hrq : rk false q < rk true i)
    (hl : entry M 1 k < entry M 1 q) (hkm : entry M 1 k ≤ entry M 1 m)
    (above : ∀ g, Anc0 M g k → g ≠ k → entry M 1 g ≤ entry M 1 k → Anc0 M g m) :
    (valuation M).v k ≤ (valuation M).v m := by
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hd := bump_e1 he
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne (mem_children_iff.mp hc).2
    omega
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
        have := bump_e1 nh.2
        omega
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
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
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk m
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm


theorem drop_bound (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ih : Before M p rk (rk false j))
    (nn : Neighbors M i d j) (hj : j < p) (hr : rk false j < rk true n)
    (fl : Front M d) (low : ¬ High M d)
    (hlt : entry M 1 (j+2) < entry M 1 (d+2)) :
    Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j) := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hl : entry M 1 (d+2) < entry M 1 d :=
    lt_of_not_ge (fun hge => low ⟨_,_,fl.first,fl.bumpCol,fl.grand,hge⟩)
  have hsame : entry M 1 d = entry M 1 j := congrArg (fun q => q.2.1) nn.same
  obtain ⟨fo,hx⟩ := fl.old nn hj
  have hz : entry M 1 (d+2) ≠ 0 := by omega
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero hz)
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hd := bump_e1 fl.bumpCol
  have hma := anc0_par (anc0_of_par M 1 _ _ hp) (par_lt _ _ _ _ hp).ne
    (mem_children_iff.mp fl.grand).2
  have hmb := anc0_par hma (by intro he;subst m;omega) (mem_children_iff.mp fl.first).2
  have hmi := anc0_par hmb (by intro he;subst m;omega) (mem_children_iff.mp nn.left).2
  have him := (mem_children nn.right).1
  have hix := (anc0_of_child nn.left).trans
    ((anc0_of_child fl.first).trans (anc0_of_child fl.grand))
  have hmx := hmi.trans hix
  have hxl := (mem_children fl.grand).2
  have hmi' := hmi.le
  have hi := (par_lt _ _ _ _ hp)
  have hw := (le1_window hxl hmx).mp
    (le1_par1_up ⟨by omega,by omega,.refl⟩ hp hxl)
  have hg := (le1_window (him.trans (mem_children nn.right).2) hmi).mpr
    (fun t ht ha hne => hw t ht (ha.trans hix) hne)
  have hj1 := nn.above
  have hj2 := nn.last
  have rank := (h.rank j (mem_children nn.right).2).2.2 (by omega)
  have hrm := (guard_rank h.rank hg).trans_lt
    ((rank.1 i (par1_of_child (mem_children_iff.mp nn.right).2 hj1)).trans hr)
  have ht := Sibling.take (i:=p) H.std
  have hC := consistent ht.1 ht.2
  obtain ⟨_,hR⟩ := rk_std ht.1 ht.2
  have hxm := (mem_children fo.grand).2
  have hgt : (valuation M).v m < (valuation (M.take p)).v (d+2) := by
    rw [read_step H hx hi (.inl hp)]
    exact v_par1_lt hC H.pre hR _ (d+2) m le_rfl hxm
      (by rwa [entry_take M 1 hx]) (by rwa [par_take _ _ _ hx])
  apply first_wins nn hj fl
  intro c hc eb k hk
  have hle := (front_of H.std hc eb hk).2
  have hkc := (mem_children_iff.mp hk).2
  have hcj := (mem_children_iff.mp hc).2
  have hji := (mem_children_iff.mp nn.right).2
  have hbc := bump_e1 eb
  have hlim := (mem_children hk).2
  have hro := rank.2.2 (by omega) c hc eb k hk
  have hrv := (h.rank _ hlim).1.trans hro
  have hmc := hmi.trans ((anc0_of_child nn.right).trans (anc0_of_child hc))
  have hb : (valuation M).v k ≤ (valuation M).v m := by
    apply ceiling H h hh ih hrm hmc eb hk hrv hr (by omega) (by omega)
    intro g ha hne hlow
    have hgi := anc0_par (anc0_par (anc0_par ha hne hkc)
      (by intro h;subst g;omega) hcj) (by intro h;subst g;omega) hji
    obtain ⟨m',hp',_,hgm⟩ := par1_near (hgi.trans hix)
      (by have := hgi.le;have := (mem_children nn.left).1;omega) (by omega)
    rw [hp] at hp'
    cases hp'
    exact hgm
  obtain ⟨a,ha⟩ := o_psi_sub hC hxm
  obtain ⟨b,hb'⟩ := o_psi_sub h.cons hlim
  rw [sf_ot (H.pre.ot_v _ hxm)] at ha
  rw [sf_ot (h.sub _ hlim (hrv.trans hr))] at hb'
  rw [ha,hb']
  exact psi_lt_psi_z_iff.mpr (.inl (hb.trans_lt hgt))

theorem first_three (hs : standard M) (nn : Neighbors M i d j)
    (fl : Front M d) (fr : Front M j) (lo : ¬ High M d)
    (eq : entry M 1 (j+2) = entry M 1 (d+2)) : EqBlock M d j 3 := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have h₀ : entry M 0 d = entry M 0 j := congrArg Prod.fst nn.same
  have h₁ : entry M 1 d = entry M 1 j := congrArg (fun t => t.2.1) nn.same
  have hlow : entry M 1 (d+2) < entry M 1 d :=
    lt_of_not_ge (fun h => lo ⟨_,_,fl.first,fl.bumpCol,fl.grand,h⟩)
  intro t ht
  interval_cases t
  · exact nn.same
  · rw [fl.bumpCol,fr.bumpCol]
    simp [bump,h₀,h₁]
  · have ha := bump_e1 fl.bumpCol
    have hb := bump_e1 fr.bumpCol
    have hd := (mem_children_iff.mp fl.grand).2
    have hj := (mem_children_iff.mp fr.grand).2
    have hdl : entry M 2 (d+2) = 0 := by
      by_contra h
      have := J _ _ h hd
      omega
    have hjl : entry M 2 (j+2) = 0 := by
      by_contra h
      have := J _ _ h hj
      omega
    rw [col_eq_entries,col_eq_entries,hdl,hjl,eq,X.r0p _ _ hd,X.r0p _ _ hj,
      X.r0p _ _ (mem_children_iff.mp fl.first).2,X.r0p _ _ (mem_children_iff.mp fr.first).2,h₀]

/-- Residual comparisons for the three branches of Ranked.complete. -/
structure Residual (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) : Prop where
  grand : ∀ i d j, Neighbors M i d j → j < p → rk false j < rk true n →
    ChgX M p false j → topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation (M.take p)).v j < (valuation M).v j →
    ¬ High M d → ¬ High M j → Front M d → Front M j →
    EqBlock M d j 3 → j+3 < M.length → Before M p rk (rk false j) →
      Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j)
  adjacent : ∀ A d j C, CL M n = A ++ d::j::C → j < p → C.length ≤ 1 →
    j ∈ CL (M.take p) n → ChgX M p true j →
    (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j →
    (valuation M).v d = (valuation M).v j → upg M j ≠ some (j+1) → CL M j ≠ [] →
    ¬ EqBlock M d j (M.length-j) →
      Divergence.Ordered ((valuation M).v j) (Divergence.kids M d) (Divergence.kids M j)
  returning : ∀ (A : List Nat) j d k, CL (M.take p) n = A ++ [j] →
    (valuation (M.take p)).o j < (valuation M).o j → (valuation M).v n < (valuation M).v j →
    Reentry M n j d k → rk true k < rk true n → (valuation M).v k = (valuation M).v n →
    CL M k ≠ [] → ¬ Matched M n k →
      Divergence.Ordered ((valuation M).v n) (Divergence.kids (M.take p) n) (Divergence.kids M k)

theorem Residual.across (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (test : Residual M p n rk) : Before M p rk (rk true n) := by
  suffices ∀ r, r ≤ rk true n → Before M p rk r by
    intro a b c nn hr
    exact this _ le_rfl nn hr
  intro r
  induction r with
  | zero => intro _ _ _ _ hr;omega
  | succ r ih =>
    intro hr i d j nn hlt
    have prev : Before M p rk (rk false j) := by
      intro a b c neighbors small
      exact ih (by omega) neighbors (by omega)
    by_contra! hfail
    obtain ⟨hj,hn⟩ := crossing H hv nn hfail
    have h' := nn.old hj
    have hg := (ht i d j h'.left h'.right h'.lt h'.next h'.same h'.above h'.last).trans_lt hfail
    have hc : ChgX M p false j := by
      by_contra he
      exact hg.ne ((H.agree hj).2 he).symm
    have I := H.inv
    have top := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hj
    apply hfail.not_ge
    by_cases link : Link M d j
    · exact linked H h hh prev nn hj (by omega) link
    have low : ¬ High M d := fun hd => link (high_links H.std nn hd)
    apply block_bound H h nn hj (by omega)
    rcases flat_or_front H nn hj hc hn with done|⟨fl,fr,le,_⟩
    · exact done
    rcases lt_or_eq_of_le le with lt|eq
    · exact drop_bound H h hh prev nn hj (by omega) fl low lt
    have he := first_three H.std nn fl fr low eq
    have hm : j+3 < M.length := by
      by_contra! h
      exact hn (fun t ht => he t (by omega))
    exact test.grand _ _ _ nn hj (by omega) hc top.1 hn hg low
      (fun hu => low (high_left H.std nn hu)) fl fr he hm prev

theorem Residual.suffice (H : Data M p) (hv : Prior M)
    (htw : Twins (M.take p) (valuation (M.take p))) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (test : Residual M p n rk) :
    Rise M p rk n ∧ HardTies M p n ∧ HardReturns M p n rk := by
  refine ⟨?_,?_,?_⟩
  · intro i d j nn _ hr _ _ _ _
    exact test.across H hv htw h hh nn hr
  · intro A d j C he hj hC hp hc hu hcol hv hn hne hd _ y w hy hw
    have ho := test.adjacent _ _ _ _ he hj hC hp hc hu hcol hv hn hne hd
    have hle := Divergence.tied_le h hh (by simp [he] : d ∈ CL M n) (by simp [he]) hv ho
    rw [hy,hw] at hle
    exact le_of_not_gt (fun hlt => hle.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨hv,hlt⟩)))
  · intro A j d k y w he hu hr hk hl hv hem _ _ _ _ _ hm _ _ _
    have ho := test.returning A j d k he hu hr hk hl hv hem hm
    exact return_le H h hh (by simp [he] : j ∈ CL (M.take p) n)
      (mem_children hk.2.1).2 hl hv ho

def ResidualChecks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → Residual M p n rk

theorem complete_of_residual (checks : ResidualChecks) : Complete :=
  complete (fun M p H hv ht rk n h hh => (checks M p H hv ht rk n h hh).suffice H hv ht h hh)

#print axioms drop_bound
#print axioms first_three
#print axioms complete_of_residual
end Ytosk.Inverse.Extension.Walk.Ranked.Relay

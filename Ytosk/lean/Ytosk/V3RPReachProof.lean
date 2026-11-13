import Ytosk.V3RPProof

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem reach_sib_le {N : Mat} (hSD : SibDec N) {p c d : Nat}
    (hc : c ∈ children N p) (hd : d ∈ children N p) (hcd : c ≤ d) : colLe (col N d) (col N c) := by
  rcases Nat.eq_or_lt_of_le hcd with rfl | hcd
  · unfold colLe; exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  obtain ⟨A, B, he⟩ := List.append_of_mem hc
  have hdB : d ∈ B := by
    rw [he] at hd
    rcases List.mem_append.mp hd with hd | hd
    · have hs := children_sorted N p
      rw [he] at hs
      have := (List.pairwise_append.mp hs).2.2 d hd c (by simp)
      omega
    · rcases List.mem_cons.mp hd with hd | hd
      · omega
      · exact hd
  exact sib_le hSD B A c he d hdB

private theorem reach_child_bump {N : Mat} (hX : SInvX N) {p c : Nat}
    (hp2 : entry N 2 p = 1) (hc : c ∈ children N p)
    (hle : colLe (bump N p) (col N c)) : col N c = bump N p := by
  have h0 := hX.r0p c p (mem_children_iff.mp hc).2
  have h1 := hX.loc.2.1 p c hp2 hc
  have h2 := hX.z2 c
  rw [entry_col] at hle ⊢
  unfold colLe at hle
  unfold bump at hle ⊢
  simp only [Prod.mk.injEq] at hle ⊢
  omega

private theorem reach_topped_children {N : Mat} (hX : SInvX N) {p : Nat}
    (hp2 : entry N 2 p = 1) (hcn : children N p ≠ []) (htop : topped N p = true) :
    ∀ c ∈ children N p, col N c = bump N p := by
  cases hl : (children N p).getLast? with
  | none => exact False.elim (hcn (List.getLast?_eq_none_iff.mp hl))
  | some d =>
    have hd := List.mem_of_getLast? hl
    have hdb : col N d = bump N p := by simpa [topped, hl] using htop
    intro c hc
    have hcd : c ≤ d := by
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.mp hl
      have hs := children_sorted N p
      rw [hA] at hc hs
      rcases List.mem_append.mp hc with hc | hc
      · exact le_of_lt ((List.pairwise_append.mp hs).2.2 c hc d (by simp))
      · simp only [List.mem_singleton] at hc; omega
    apply reach_child_bump hX hp2 hc
    rw [← hdb]
    exact reach_sib_le hX.loc.1 hc hd hcd


/-- The endpoint alternative, with an arbitrary starting call. -/
def CallReach (M : Mat) (c : ColCall) (x : Nat) : Prop :=
  ColPath M c (false, x) ∨ ∃ p, ColPath M c (false, p) ∧
    x ∈ children M p ∧ col M x = bump M p ∧ children M x = []

private theorem callReach_prepend {M : Mat} {c d : ColCall} {x : Nat}
    (hp : ColPath M c d) (h : CallReach M d x) : CallReach M c x := by
  rcases h with h | ⟨p, h, hc, hb, hl⟩
  · exact Or.inl (hp.trans h)
  · exact Or.inr ⟨p, hp.trans h, hc, hb, hl⟩

/-- UAT forces an upgrader of a topped column to be its predecessor. -/
theorem topped_upgrade_pred {M : Mat} (hUAT : UAT M) {c : Nat}
    (hu : isUpg M c = true) (ht : topped M c = true) : upg M (c - 1) = some c := by
  obtain ⟨k, hk⟩ := WfCofH1.isUpg_exists hu
  have hc : c = k + 1 := by
    by_contra hn
    have hh := hUAT k c hk hn
    rw [ht] at hh
    contradiction
  simpa [hc] using hk

private theorem callReach_upgrade {M : Mat} (hZ2 : Z2 M) {c : ColCall} {x k : Nat}
    (h : CallReach M c x) (hx : x < M.length) (hu : upg M x = some k) :
    ColPath M c (false, k) := by
  have h1 := (upg_e12 hu).1
  have h2 : entry M 2 x = 0 := by have := (upg_e12 hu).2; have := hZ2 x; omega
  rcases h with h | ⟨p, _, _, hb, _⟩
  · exact h.tail (ColStep.upgrade hx h1 h2 hu)
  · have hh : entry M 2 x = 1 := e2_of_col hb
    omega

private theorem split_last_props {M : Mat} {i j : Nat} {J : List Nat}
    (h : children M i = J ++ [j]) : j ∈ children M i ∧ ∀ c ∈ children M i, c ≤ j := by
  refine ⟨by rw [h]; simp, ?_⟩
  intro c hc
  have hs := children_sorted M i
  rw [h] at hc hs
  rcases List.mem_append.mp hc with hc | hc
  · exact le_of_lt ((List.pairwise_append.mp hs).2.2 c hc j (by simp))
  · have : c = j := List.mem_singleton.mp hc; omega

private theorem child_le_end {M : Mat} {i j z : Nat} (he : EndAt M i z)
    (hj : j ∈ children M i) : j ≤ z := by
  by_contra hn
  exact he.2.2 (anc_between (anc0_of_child hj) (z + 1) (by have := he.1; omega) (by omega))

/-- Later siblings of a non-bump child cannot be bump children. -/
theorem nonbump_later {M : Mat} (hX : SInvX M) {i c d : Nat}
    (hc : c ∈ children M i) (hd : d ∈ children M i) (hcd : c < d)
    (hcb : col M c ≠ bump M i) : col M d ≠ bump M i := by
  intro hdb
  have hp2 := hX.loc.2.2.1 i d hd hdb
  apply hcb
  apply reach_child_bump hX hp2 hc
  rw [← hdb]
  exact reach_sib_le hX.loc.1 hc hd (by omega)

/-- Entering the last bump child's subtree, using induction only below its children. -/
private theorem bump_subtree_reach {M : Mat} (hX : SInvX M) {i j z : Nat} {J R : List Nat}
    (hi : i < M.length) (hj : children M i = J ++ j :: R) (hb : col M j = bump M i)
    (hR : ∀ c ∈ R, col M c ≠ bump M i) (he : EndAt M j z) (hz : z < M.length)
    (IH : ∀ k e, i < k → e ≤ z → EndAt M k e → CallReach M (true, k) e) :
    CallReach M (false, i) z := by
  have hjmem : j ∈ children M i := by rw [hj]; simp
  have hi2 := hX.loc.2.2.1 i j hjmem hb
  have hi1 : entry M 1 i ≠ 0 := by intro h; have := hX.r12 i h; omega
  rcases List.eq_nil_or_concat (children M j) with hnil | ⟨K, k, hk⟩
  · have hje : j = z := endAt_leaf he hz (by simp [hnil])
    subst z
    exact Or.inr ⟨i, .refl, hjmem, hb, hnil⟩
  · rw [List.concat_eq_append] at hk
    obtain ⟨hkm, hmax⟩ := split_last_props hk
    have hke := endAt_last hkm hmax he hz
    have hik : i < k := by have := (mem_children hjmem).1; have := (mem_children hkm).1; omega
    have hkr := IH k z hik le_rfl hke
    exact callReach_prepend (.single (ColStep.bump hi hi1 (by omega) hj hb hR hk)) hkr

/-- Topped upgrade targets can be entered at their v-call. -/
private theorem topped_subtree_reach {M : Mat} (hX : SInvX M) {i d z : Nat}
    (hid : i < d) (hd : d < M.length) (hu : isUpg M d = true) (ht : topped M d = true)
    (he : EndAt M d z) (hz : z < M.length)
    (IH : ∀ k e, i < k → e ≤ z → EndAt M k e → CallReach M (true, k) e) :
    CallReach M (false, d) z := by
  rcases List.eq_nil_or_concat (children M d) with hnil | ⟨J, j, hj⟩
  · have hdz := endAt_leaf he hz (by simp [hnil])
    subst z
    exact Or.inl .refl
  · rw [List.concat_eq_append] at hj
    obtain ⟨hjm, hmax⟩ := split_last_props hj
    have hd2 : entry M 2 d = 1 := by
      have hup := topped_upgrade_pred hX.toSInv.uat hu ht
      have := upg_target_e2 hup
      have := hX.z2 d
      omega
    have hb := reach_topped_children hX hd2 (by rw [hj]; simp) ht j hjm
    have hje := endAt_last hjm hmax he hz
    apply bump_subtree_reach hX hd (R := []) hj hb (by simp) hje hz
    intro k e hdk hez hek
    exact IH k e (by omega) hez hek

/-- Continue through all later siblings, each an uncounted non-bump upgrade target. -/
private theorem skipped_tail_reach {M : Mat} (hX : SInvX M) {i z : Nat}
    (he : EndAt M i z) (hz : z < M.length)
    (IH : ∀ k e, i < k → e ≤ z → EndAt M k e → CallReach M (true, k) e) :
    ∀ (R L : List Nat) (e : Nat) (start : ColCall), children M i = L ++ e :: R →
      (∀ d ∈ R, ¬ Counted M i d ∧ col M d ≠ bump M i) →
      (∀ t, t ≤ z → EndAt M e t → CallReach M start t) → CallReach M start z := by
  intro R
  induction R with
  | nil =>
    intro L e start hch _ hstart
    have hch' : children M i = L ++ [e] := hch
    obtain ⟨hem, hmax⟩ := split_last_props hch'
    exact hstart z le_rfl (endAt_last hem hmax he hz)
  | cons d R ihr =>
    intro L e start hch hskip hstart
    obtain ⟨hed, hem, hdm, hbetween⟩ := split_consec (children_sorted M i) hch
    have hdM := (mem_children hdm).2
    have hdz := child_le_end he hdm
    have hde := endAt_sib hem hdm hed hbetween
    have hprior := hstart (d - 1) (by omega) hde
    obtain ⟨hnc, hnb⟩ := hskip d (by simp)
    have hut := (not_counted_iff hnc).resolve_left hnb
    have hu := topped_upgrade_pred hX.toSInv.uat hut.1 hut.2
    have hpath := callReach_upgrade hX.z2 hprior (by omega) hu
    apply ihr (L ++ [e]) d start (by simpa [List.append_assoc] using hch)
      (fun a ha => hskip a (by simp [ha]))
    intro t htz hdt
    have hid : i < d := (mem_children hdm).1
    have hdtM : t < M.length := by omega
    have hnext := topped_subtree_reach hX hid hdM hut.1 hut.2 hdt hdtM
      (fun k q hik hqt hke => IH k q hik (by omega) hke)
    exact callReach_prepend hpath hnext

private theorem first_split {M : Mat} {i : Nat} (hn : children M i ≠ []) :
    ∃ R, children M i = (i + 1) :: R := by
  cases hc : children M i with
  | nil => exact False.elim (hn hc)
  | cons c cs =>
    have hfirst := first_child (show c ∈ children M i by rw [hc]; simp)
    have hci := (mem_children (show c ∈ children M i by rw [hc]; simp)).1
    have hle : c ≤ i + 1 := by
      rw [hc] at hfirst
      rcases List.mem_cons.mp hfirst with h | h
      · omega
      · have hs := children_sorted M i
        rw [hc] at hs
        have := (List.pairwise_cons.mp hs).1 _ h
        omega
    have hh : c = i + 1 := by omega
    exact ⟨cs, by rw [hh]⟩

/-- The last element satisfying a predicate splits a finite list into an initial part and a failing tail. -/
private theorem last_matching {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ l : List α, (∃ x ∈ l, P x) → ∃ L x R, l = L ++ x :: R ∧ P x ∧ ∀ y ∈ R, ¬ P y := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hex
    by_cases htail : ∃ x ∈ l, P x
    · obtain ⟨L, x, R, he, hp, hn⟩ := ih htail
      exact ⟨a :: L, x, R, by simp [he], hp, hn⟩
    · refine ⟨[], a, l, rfl, ?_, ?_⟩
      · obtain ⟨x, hx, hp⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact False.elim (htail ⟨x, hx, hp⟩)
      · intro y hy hp
        exact htail ⟨y, hy, hp⟩

/-- Every subtree's o-call reaches its final v-call or the parent of its final leaf bump. -/
theorem colReach_of_endAt {M : Mat} (hX : SInvX M) {i z : Nat}
    (he : EndAt M i z) (hz : z < M.length) : ColReach M i z := by
  suffices key : ∀ n i z, z - i = n → EndAt M i z → z < M.length → CallReach M (true, i) z by
    exact key (z - i) i z rfl he hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i z hsize he hz
    have hi : i < M.length := by have := he.1; omega
    have IH : ∀ k e, i < k → e ≤ z → EndAt M k e → CallReach M (true, k) e := by
      intro k e hik hez hek
      exact ih (e - k) (by have := hek.1; have := he.1; omega) k e rfl hek (by omega)
    by_cases hnil : CL M i = []
    · have hopen : ColPath M (true, i) (false, i) := .single (ColStep.uncounted hi hnil)
      have hnc : ∀ c ∈ children M i, ¬ Counted M i c := no_cnt_of_cl_nil hnil
      by_cases hbump : ∃ j ∈ children M i, col M j = bump M i
      · obtain ⟨J, j, R, hch, hjb, hR⟩ := last_matching (fun j => col M j = bump M i) _ hbump
        apply skipped_tail_reach hX he hz IH R J j (true, i) hch
        · intro d hd
          have hdm : d ∈ children M i := by rw [hch]; simp [hd]
          exact ⟨hnc d hdm, hR d hd⟩
        · intro t htz hjt
          exact callReach_prepend hopen (bump_subtree_reach hX hi hch hjb hR hjt (by omega)
            (fun k e hik het hek => IH k e hik (by omega) hek))
      · by_cases hchNil : children M i = []
        · have hiz := endAt_leaf he hz (by simp [hchNil])
          subst z
          exact Or.inl hopen
        · obtain ⟨R, hch⟩ := first_split hchNil
          have hdm : i + 1 ∈ children M i := by rw [hch]; simp
          have hnb : col M (i + 1) ≠ bump M i := fun hb => hbump ⟨_, hdm, hb⟩
          have hut := (not_counted_iff (hnc _ hdm)).resolve_left hnb
          have hu : upg M i = some (i + 1) := by simpa using topped_upgrade_pred hX.toSInv.uat hut.1 hut.2
          have h1 := (upg_e12 hu).1
          have h2 : entry M 2 i = 0 := by have := (upg_e12 hu).2; have := hX.z2 i; omega
          have hpath := hopen.tail (ColStep.upgrade hi h1 h2 hu)
          apply skipped_tail_reach hX he hz IH R [] (i + 1) (true, i) hch
          · intro d hd
            have hdm' : d ∈ children M i := by rw [hch]; simp [hd]
            exact ⟨hnc d hdm', fun hb => hbump ⟨d, hdm', hb⟩⟩
          · intro t htz hdt
            exact callReach_prepend hpath (topped_subtree_reach hX (by omega) (mem_children hdm).2
              hut.1 hut.2 hdt (by omega) (fun k e hik het hek => IH k e hik (by omega) hek))
    · obtain ⟨Lc, e, hCL⟩ : ∃ Lc e, CL M i = Lc ++ [e] := by
        rcases List.eq_nil_or_concat (CL M i) with hh | ⟨L, e, hh⟩
        · contradiction
        · exact ⟨L, e, by simpa using hh⟩
      have hemCL : e ∈ CL M i := by rw [hCL]; simp
      have hem : e ∈ children M i := (List.mem_filter.mp hemCL).1
      have hcnt : Counted M i e := by
        have := (List.mem_filter.mp hemCL).2
        simpa only [decide_eq_true_eq] using this
      have hmax : ∀ c ∈ CL M i, c ≤ e := by
        intro c hc
        have hs := cl_sorted M i
        rw [hCL] at hc hs
        rcases List.mem_append.mp hc with hc | hc
        · exact le_of_lt ((List.pairwise_append.mp hs).2.2 c hc e (by simp))
        · have : c = e := List.mem_singleton.mp hc; omega
      obtain ⟨L, R, hch⟩ := List.append_of_mem hem
      apply skipped_tail_reach hX he hz IH R L e (true, i) hch
      · intro d hd
        have hdm : d ∈ children M i := by rw [hch]; simp [hd]
        have hed : e < d := (sib_order (children_sorted M i) hch).2 d hd
        refine ⟨?_, nonbump_later hX hem hdm hed hcnt.1⟩
        intro hdc
        have hdCL : d ∈ CL M i := List.mem_filter.mpr ⟨hdm, by simpa using hdc⟩
        have := hmax d hdCL
        omega
      · intro t htz het
        exact callReach_prepend (.single (ColStep.counted hi hCL))
          (IH e t (mem_children hem).1 htz het)

/-- In particular, the last root's structural path reaches the matrix's last column. -/
theorem hColReach_holds : HColReach := by
  intro M hM hS hne _ R hA _
  have hlen : 0 < M.length := List.length_pos_of_ne_nil hne
  apply colReach_of_endAt (sInvXJ_std hM hS).1 (hz := by omega)
  refine ⟨hA.le, (fun t hRt htx => anc_between hA t hRt htx), ?_⟩
  intro hn
  have hRne : R ≠ M.length - 1 + 1 := by have := hA.le; omega
  have := anc0_lt_len hn hRne
  omega

/-- RPType now uses only the existing good-valuation leaf; structural reach is proved. -/
theorem rpType_holds (hGood : WfCofH2.HGood3) : RPType :=
  rpType_of_colReach hGood hColReach_holds

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Surjectivity with the eight cofinality leaves and no rightmost-path assumption. -/
theorem translation_surj_res31
    (hG : WfCofH2.HGood3)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP (rpType_holds hG)) hE hRS hDL hDS hG0 hSt (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt



end

#print axioms topped_upgrade_pred
#print axioms nonbump_later
#print axioms colReach_of_endAt
#print axioms hColReach_holds
#print axioms rpType_holds
#print axioms translation_surj_res31

end Ytosk.V3Main.SeedPF

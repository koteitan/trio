import Ytosk.V3DiagStep

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem ds_sib_le {N : Mat} (hSD : SibDec N) {p c d : Nat}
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

private theorem ds_child_bump {N : Mat} (hX : SInvX N) {p c : Nat}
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

private theorem ds_topped_children {N : Mat} (hX : SInvX N) {p : Nat}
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
    apply ds_child_bump hX hp2 hc
    rw [← hdb]
    exact ds_sib_le hX.loc.1 hc hd hcd



private theorem topped_cl_nil {M : Mat} (hX : SInvX M) {i : Nat}
    (hu : isUpg M i = true) (ht : topped M i = true) : CL M i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have hcc := cl_mem_children hc
  have hcnt : Counted M i c := by simpa using (List.mem_filter.mp hc).2
  have hi2 : entry M 2 i = 1 := by
    have hh := upg_target_e2 (topped_upgrade_pred hX.toSInv.uat hu ht)
    have := hX.z2 i
    omega
  have hn : children M i ≠ [] := by intro hn; rw [hn] at hcc; simp at hcc
  exact hcnt.1 (ds_topped_children hX hi2 hn ht c hcc)

private theorem path_drop_empty_o {M : Mat} {i : Nat} {finish : ColCall}
    (hCL : CL M i = []) (hf : finish.1 = false) (h : ColPath M (true, i) finish) :
    ColPath M (false, i) finish := by
  rcases h.cases_head with he | ⟨c, hs, hp⟩
  · have := congrArg Prod.fst he
    simp [hf] at this
  · cases hs with
    | counted hi hcl => rw [hCL] at hcl; simp at hcl
    | uncounted => exact hp

private theorem topped_v_reach {M : Mat} (hX : SInvX M) {i z : Nat}
    (hu : isUpg M i = true) (ht : topped M i = true) (he : EndAt M i z) (hz : z < M.length) :
    CallReach M (false, i) z := by
  have hCL := topped_cl_nil hX hu ht
  rcases colReach_of_endAt hX he hz with hp | ⟨p, hp, hm, hb, hn⟩
  · exact Or.inl (path_drop_empty_o hCL rfl hp)
  · exact Or.inr ⟨p, path_drop_empty_o hCL rfl hp, hm, hb, hn⟩

private theorem reach_upgrade_path {M : Mat} (hZ2 : Z2 M) {start : ColCall} {e d : Nat}
    (h : CallReach M start e) (he : e < M.length) (hu : upg M e = some d) :
    ColPath M start (false, d) := by
  have h1 := (upg_e12 hu).1
  have h2 : entry M 2 e = 0 := by have := (upg_e12 hu).2; have := hZ2 e; omega
  rcases h with hp | ⟨p, _, _, hb, _⟩
  · exact hp.tail (ColStep.upgrade he h1 h2 hu)
  · have hh : entry M 2 e = 1 := e2_of_col hb
    omega

private theorem skipped_target {M : Mat} (hX : SInvX M) {i d : Nat} :
    ∀ (R L : List Nat) (e : Nat) (start : ColCall), children M i = L ++ e :: R → d ∈ R →
      (∀ k ∈ R, ¬ Counted M i k ∧ col M k ≠ bump M i) →
      (∀ t, EndAt M e t → t < M.length → CallReach M start t) →
      ColPath M start (false, d) := by
  intro R
  induction R with
  | nil => simp
  | cons k R ih =>
    intro L e start hch hd hskip hstart
    obtain ⟨hek, hem, hkm, hbetween⟩ := split_consec (children_sorted M i) hch
    have hkM := (mem_children hkm).2
    have heEnd := endAt_sib hem hkm hek hbetween
    obtain ⟨hnc, hnb⟩ := hskip k (by simp)
    have hut := (not_counted_iff hnc).resolve_left hnb
    have hup := topped_upgrade_pred hX.toSInv.uat hut.1 hut.2
    have hp := reach_upgrade_path hX.z2 (hstart (k - 1) heEnd (by omega)) (by omega) hup
    rcases List.mem_cons.mp hd with hkd | hd
    · subst d; exact hp
    · apply ih (L ++ [e]) k start (by simpa [List.append_assoc] using hch) hd
        (fun k hk => hskip k (by simp [hk]))
      intro t hkt ht
      have hh := topped_v_reach hX hut.1 hut.2 hkt ht
      rcases hh with h | ⟨p, h, hm, hb, hn⟩
      · exact Or.inl (hp.trans h)
      · exact Or.inr ⟨p, hp.trans h, hm, hb, hn⟩

private theorem split_last_props {M : Mat} {i j : Nat} {J : List Nat}
    (h : children M i = J ++ [j]) : j ∈ children M i ∧ ∀ c ∈ children M i, c ≤ j := by
  refine ⟨by rw [h]; simp, ?_⟩
  intro c hc
  have hs := children_sorted M i
  rw [h] at hc hs
  rcases List.mem_append.mp hc with hc | hc
  · exact le_of_lt ((List.pairwise_append.mp hs).2.2 c hc j (by simp))
  · have : c = j := List.mem_singleton.mp hc; omega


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


private theorem ds_bump_subtree_reach {M : Mat} (hX : SInvX M) {i j z : Nat} {J R : List Nat}
    (hi : i < M.length) (hj : children M i = J ++ j :: R) (hb : col M j = bump M i)
    (hR : ∀ c ∈ R, col M c ≠ bump M i) (he : EndAt M j z) (hz : z < M.length) :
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
    have hkr : CallReach M (true, k) z := colReach_of_endAt hX hke hz
    have hp : ColPath M (false, i) (true, k) := .single (ColStep.bump hi hi1 (by omega) hj hb hR hk)
    rcases hkr with h | ⟨p, h, hm, hb, hn⟩
    · exact Or.inl (hp.trans h)
    · exact Or.inr ⟨p, hp.trans h, hm, hb, hn⟩


/-- The parent walk visits every uncounted non-bump child on the final ancestor path. -/
theorem colPath_to_uncounted_last {M : Mat} (hX : SInvX M) {i d x : Nat}
    (hx : x + 1 = M.length) (hpd : par M 0 d = some i) (hdx : Anc0 M d x)
    (hnc : ¬ Counted M i d) (hnb : col M d ≠ bump M i) :
    ColPath M (true, i) (false, d) := by
  have hdM : d < M.length := by have := hdx.le; omega
  have hiM : i < M.length := by have := par_lt M 0 d i hpd; omega
  have hdm : d ∈ children M i := mem_children_iff.mpr ⟨hdM, hpd⟩
  have hlast := children_le_of_anc_last hdx hx hpd
  by_cases hnil : CL M i = []
  · have hopen : ColPath M (true, i) (false, i) := .single (ColStep.uncounted hiM hnil)
    have hncAll := no_cnt_of_cl_nil hnil
    by_cases hbump : ∃ j ∈ children M i, col M j = bump M i
    · obtain ⟨J, j, R, hch, hjb, hR⟩ := last_matching (fun j => col M j = bump M i) _ hbump
      have hdR : d ∈ R := by
        rw [hch] at hdm
        rcases List.mem_append.mp hdm with hdJ | hdR
        · have hjmem : j ∈ children M i := by rw [hch]; simp
          have := (sib_order (children_sorted M i) hch).1 d hdJ
          have := hlast j hjmem
          omega
        · rcases List.mem_cons.mp hdR with h | h
          · subst d; contradiction
          · exact h
      apply skipped_target hX R J j (true, i) hch hdR
        (fun k hk => ⟨hncAll k (by rw [hch]; simp [hk]), hR k hk⟩)
      intro t he ht
      have hh := ds_bump_subtree_reach hX hiM hch hjb hR he ht
      rcases hh with hp | ⟨p, hp, hm, hb, hn⟩
      · exact Or.inl (hopen.trans hp)
      · exact Or.inr ⟨p, hopen.trans hp, hm, hb, hn⟩
    · have hn : children M i ≠ [] := by intro he; rw [he] at hdm; simp at hdm
      obtain ⟨R, hch⟩ := first_split hn
      have hkm : i + 1 ∈ children M i := by rw [hch]; simp
      have hkb : col M (i + 1) ≠ bump M i := fun hb => hbump ⟨_, hkm, hb⟩
      have hut := (not_counted_iff (hncAll _ hkm)).resolve_left hkb
      have hu : upg M i = some (i + 1) := by simpa using topped_upgrade_pred hX.toSInv.uat hut.1 hut.2
      have h1 := (upg_e12 hu).1
      have h2 : entry M 2 i = 0 := by have := (upg_e12 hu).2; have := hX.z2 i; omega
      have hp := hopen.tail (ColStep.upgrade hiM h1 h2 hu)
      rw [hch] at hdm
      rcases List.mem_cons.mp hdm with hd | hd
      · subst d; exact hp
      · apply skipped_target hX R [] (i + 1) (true, i) hch hd
          (fun k hk => ⟨hncAll k (by rw [hch]; simp [hk]), fun hb => hbump ⟨k, by rw [hch]; simp [hk], hb⟩⟩)
        intro t he ht
        have hh := topped_v_reach hX hut.1 hut.2 he ht
        rcases hh with hh | ⟨p, hh, hm, hb, hn⟩
        · exact Or.inl (hp.trans hh)
        · exact Or.inr ⟨p, hp.trans hh, hm, hb, hn⟩
  · obtain ⟨Lc, e, hCL⟩ : ∃ Lc e, CL M i = Lc ++ [e] := by
      rcases List.eq_nil_or_concat (CL M i) with he | ⟨L, e, he⟩
      · contradiction
      · exact ⟨L, e, by simpa using he⟩
    have heCL : e ∈ CL M i := by rw [hCL]; simp
    have hem := cl_mem_children heCL
    have hecnt : Counted M i e := by simpa using (List.mem_filter.mp heCL).2
    have hed : e < d := by
      have := hlast e hem
      have : e ≠ d := by intro h; subst e; contradiction
      omega
    have hmax : ∀ c ∈ CL M i, c ≤ e := by
      intro c hc
      have hs := cl_sorted M i
      rw [hCL] at hc hs
      rcases List.mem_append.mp hc with hc | hc
      · exact le_of_lt ((List.pairwise_append.mp hs).2.2 c hc e (by simp))
      · have : c = e := List.mem_singleton.mp hc; omega
    obtain ⟨L, R, hch⟩ := List.append_of_mem hem
    have hdR : d ∈ R := by
      have hdm' : d ∈ L ++ e :: R := by rwa [← hch]
      rcases List.mem_append.mp hdm' with hdL | hdR
      · have := (sib_order (children_sorted M i) hch).1 d hdL; omega
      · rcases List.mem_cons.mp hdR with hd | hd
        · omega
        · exact hd
    apply skipped_target hX R L e (true, i) hch hdR
    · intro k hk
      have hkm : k ∈ children M i := by rw [hch]; simp [hk]
      have hek := (sib_order (children_sorted M i) hch).2 k hk
      refine ⟨?_, nonbump_later hX hem hkm hek hecnt.1⟩
      intro hkc
      have hkCL : k ∈ CL M i := List.mem_filter.mpr ⟨hkm, by simpa using hkc⟩
      have := hmax k hkCL
      omega
    · intro t he ht
      have hh : CallReach M (true, e) t := colReach_of_endAt hX he ht
      have hp : ColPath M (true, i) (true, e) := .single (ColStep.counted hiM hCL)
      rcases hh with hh | ⟨p, hh, hm, hb, hn⟩
      · exact Or.inl (hp.trans hh)
      · exact Or.inr ⟨p, hp.trans hh, hm, hb, hn⟩

/-- The non-bump uncounted case is now entirely structural plus backward diagonal transmission. -/
theorem diag_step_uncounted_nonbump {M : Mat} {ρ : Valn} (hX : SInvX M)
    (hC : Cons M ρ) (hG : Good3 M ρ) {c d x : Nat}
    (hx : x + 1 = M.length) (hpd : par M 0 d = some c) (hdx : Anc0 M d x)
    (hnc : ¬ Counted M c d) (hnb : col M d ≠ bump M c)
    {a B ν : T} (hD : DiagAt a B ν (ρ.o d)) : ∃ a', DiagAt a' B ν (ρ.o c) := by
  have hdM : d < M.length := by have := hdx.le; omega
  have hut := (not_counted_iff hnc).resolve_left hnb
  have hCL := topped_cl_nil hX hut.1 hut.2
  have hvD := diag_v_of_o hC hG hdM hCL hD
  exact colPath_diag hC hG (colPath_to_uncounted_last hX hx hpd hdx hnc hnb) hvD

/-- Only a diagonal node at the very top of a bump child's o-value remains to be supplied. -/
def HDiagStepBumpTop : Prop :=
  ∀ A tA a b μ, DiagCase A tA a b μ → ∀ r, BRoot A r → ∀ ρ rk, Cons A ρ → Rk A rk →
    ∀ c d, par A 0 d = some c → Anc0 A d r → col A d = bump A c →
      ∀ B ν, ρ.o d = psi (ρ.v d) B z → DiagAt (ρ.v d) B ν (ρ.o d) →
        ∃ a', DiagAt a' B ν (ρ.o c)

private theorem diag_app_inv {a B ν t : T} (ht : t ≠ z) :
    ∀ A, DiagAt a B ν (app A t) → DiagAt a B ν t := by
  intro A
  induction A with
  | z => exact fun h => h
  | psi s y c _ _ ih =>
    intro h
    apply ih
    apply DiagAt.rest_inv (by intro he; exact ht (app_eq_z he).2)
    exact h

private theorem diag_step_inv {a B ν v pre s y : T} (hot : isOT (psi s y z) = true)
    (hD : DiagAt a B ν (step v pre s y z)) : DiagAt a B ν (psi s y z) := by
  rcases step_cases (a := v) (b := pre) hot with ⟨A, he⟩ | ⟨he, _, hy, _, _⟩
  · rw [he] at hD
    exact diag_app_inv (by simp) A hD
  · rw [he] at hD
    exact DiagAt.arg hy hD.not_succ hD

/-- Away from the top node, a last-counted-child frame can also be inverted. -/
theorem diag_o_last_counted_inv {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
    {d k : Nat} {K : List Nat} (hd : d < M.length) (hCL : CL M d = K ++ [k])
    {a B ν : T} (hD : DiagAt a B ν (ρ.o d)) (hnt : ρ.o d ≠ psi (ρ.v d) B z) :
    DiagAt a B ν (ρ.o k) := by
  have hkm : k ∈ CL M d := by rw [hCL]; simp
  have hkM := (mem_children (cl_mem_children hkm)).2
  obtain ⟨s, y, hsy⟩ := o_psi_form hC hkM
  obtain ⟨hs, hp⟩ := cl_vals hC hG hd
  have hs' : ∀ t ∈ K.map ρ.o ++ [ρ.o k], Single t := by simpa [hCL] using hs
  have hp' : (K.map ρ.o ++ [ρ.o k]).Pairwise (fun a b => b ≤ a) := by simpa [hCL] using hp
  have he : ρ.o d = psi (ρ.v d) (step (ρ.v d) (spArg (ρ.v d) z (sumN (K.map ρ.o))) s y z) z := by
    rw [o_cl_eq hC hG hd, hCL, List.map_append, List.map_singleton,
      sumN_snoc_dec hs' hp', spArg_app, hsy, spArg_single]
  rw [he] at hD hnt
  have harg := ne_of_gt (arg_lt_of_cl hC hG hd (by rw [hCL]; simp))
  have harg' : step (ρ.v d) (spArg (ρ.v d) z (sumN (K.map ρ.o))) s y z ≠ z := by
    intro hh
    have h0 : ρ.o d = psi (ρ.v d) z z := by rw [he, hh]
    rw [o_cl_eq hC hG hd] at h0
    exact harg (T.psi.inj h0).2.1
  have hdarg := DiagAt.arg_inv hD harg' (by rintro ⟨rfl, hh⟩; exact hnt (by rw [hh]))
  rw [hsy]
  exact diag_step_inv (by rw [← hsy]; exact hG.ot_o k hkM) hdarg

/-- A non-top point at a bump child returns through its last counted child. -/
theorem diag_step_bump_last_counted {M : Mat} {ρ : Valn} (hX : SInvX M)
    (hC : Cons M ρ) (hG : Good3 M ρ) {c d k x : Nat}
    (hx : x + 1 = M.length) (hpd : par M 0 d = some c) (hpk : par M 0 k = some d)
    (hkx : Anc0 M k x) (hb : col M d = bump M c) (hcnt : Counted M d k)
    {a B ν : T} (hD : DiagAt a B ν (ρ.o d)) (hnt : ρ.o d ≠ psi (ρ.v d) B z) :
    ∃ a', DiagAt a' B ν (ρ.o c) := by
  have hdx : Anc0 M d x := (anc0_of_par M 0 d k hpk).trans hkx
  have hkM : k < M.length := by have := hkx.le; omega
  have hdM : d < M.length := by have := hdx.le; omega
  have hcM : c < M.length := by have := par_lt M 0 d c hpd; omega
  have hdm : d ∈ children M c := mem_children_iff.mpr ⟨hdM, hpd⟩
  have hkm : k ∈ children M d := mem_children_iff.mpr ⟨hkM, hpk⟩
  have hdmax := children_le_of_anc_last hdx hx hpd
  have hkmax := children_le_of_anc_last hkx hx hpk
  have hcd := split_last_max _ d (children_sorted M c) hdm hdmax
  have hdk := split_last_max _ k (children_sorted M d) hkm hkmax
  have hkCL : k ∈ CL M d := List.mem_filter.mpr ⟨hkm, by simpa using hcnt⟩
  have hCLd := split_last_max _ k (cl_sorted M d) hkCL
    (fun e he => hkmax e (cl_mem_children he))
  have hdiagk := diag_o_last_counted_inv hC hG hdM hCLd hD hnt
  have hc2 := hX.loc.2.2.1 c d hdm hb
  have hc1 : entry M 1 c ≠ 0 := by intro h; have := hX.r12 c h; omega
  have hvdiag := diag_v_last_bump_child hC hG hcM hc1 (by omega) (R := []) hcd hb (by simp) hdk hdiagk
  have hCLc : CL M c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hem := cl_mem_children he
    have hce : Counted M c e := by simpa using (List.mem_filter.mp he).2
    apply hce.1
    apply ds_child_bump hX hc2 hem
    rw [← hb]
    exact ds_sib_le hX.loc.1 hem hdm (hdmax e hem)
  exact ⟨a, diag_o_of_v hC hG hcM hCLc hvdiag⟩

theorem hDiagStep_uncounted_nonbump (hGood : WfCofH2.HGood3)
    {A : Mat} {tA a b μ : T} (hcase : DiagCase A tA a b μ)
    {r : Nat} (hr : BRoot A r) {ρ : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons A ρ) (hR : Rk A rk) {c d : Nat} (hpar : par A 0 d = some c)
    (hdr : Anc0 A d r) (hnc : ¬ Counted A c d) (hnb : col A d ≠ bump A c)
    {a' B ν : T} (hD : DiagAt a' B ν (ρ.o d)) : ∃ a'', DiagAt a'' B ν (ρ.o c) := by
  obtain ⟨hA, hS, hne, _, _, _⟩ := hcase
  have hG := hGood A ρ rk hA hS hne hC hR
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hrx : Anc0 A r (A.length - 1) := anc0_of_par A _ r _ hr
  exact diag_step_uncounted_nonbump (sInvXJ_std hA hS).1 hC hG (by omega) hpar (hdr.trans hrx) hnc hnb hD


/-- Every child of a bump child counts: RowJ and BumpLeaf force its row 2 to zero. -/
theorem bump_child_children_counted {M : Mat} (hX : SInvX M) (hJ : RowJ M)
    {c d : Nat} (hd : d ∈ children M c) (hb : col M d = bump M c) :
    ∀ k ∈ children M d, Counted M d k := by
  intro k hk
  have hdk : par M 0 k = some d := (mem_children_iff.mp hk).2
  have hcd1 : entry M 1 d = entry M 1 c := e1_of_col hb
  have hk2 : entry M 2 k = 0 := by
    by_contra hn
    have h1 := hJ k d hn hdk
    have hh := hX.loc.2.2.2 c d k hd hb hk (by omega)
    exact hn hh.1
  refine ⟨?_, ?_⟩
  · intro hkb
    have hk2' : entry M 2 k = 1 := e2_of_col hkb
    omega
  · rintro ⟨hu, _⟩
    obtain ⟨e, he⟩ := WfCofH1.isUpg_exists hu
    have := upg_target_e2 he
    omega

private theorem diag_same_argument_index {a s B ν : T} (h : DiagAt a B ν (psi s B z)) : a = s := by
  have hBn := h.node
  cases h with
  | here => rfl
  | arg _ _ hd =>
    have hh := hd.cof_omega
    rw [hBn.2] at hh
    contradiction
  | sub _ _ _ => exact False.elim (hBn.1 rfl)

/-- HDiagStep reduces to the top-node case at a bump child; all other branches are proved. -/
theorem hDiagStep_of_BT (hBT : HDiagStepBumpTop) (hGood : WfCofH2.HGood3) : WfCofC2.HDiagStep := by
  intro A tA a b μ hcase r hr ρ rk hC hR c d hpd hdr a' B ν hD
  obtain ⟨hA, hS, hne, hz, hv, hdiag⟩ := hcase
  have hcase : DiagCase A tA a b μ := ⟨hA, hS, hne, hz, hv, hdiag⟩
  have hG := hGood A ρ rk hA hS hne hC hR
  obtain ⟨hX, hJ⟩ := sInvXJ_std hA hS
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hne
  have hx : A.length - 1 + 1 = A.length := by omega
  have hrx : Anc0 A r (A.length - 1) := anc0_of_par A _ r _ hr
  have hdx := hdr.trans hrx
  by_cases hcnt : Counted A c d
  · exact diag_step_counted hC hG hx hpd hdx hcnt hD
  · by_cases hb : col A d = bump A c
    · by_cases htop : ρ.o d = psi (ρ.v d) B z
      · have ha : a' = ρ.v d := by
          apply diag_same_argument_index
          rwa [htop] at hD
        subst a'
        exact hBT A tA a b μ hcase r hr ρ rk hC hR c d hpd hdr hb B ν htop hD
      · have hrlt : r < A.length - 1 := par_lt A _ _ r hr
        have hdlt : d < A.length - 1 := by have := hdr.le; omega
        obtain ⟨k, hk, hkx⟩ := child_toward hdx (by omega) (by omega)
        have hdM : d < A.length := by omega
        have hdm : d ∈ children A c := mem_children_iff.mpr ⟨hdM, hpd⟩
        have hkcnt := bump_child_children_counted hX hJ hdm hb k hk
        exact diag_step_bump_last_counted hX hC hG hx hpd (mem_children_iff.mp hk).2 hkx hb hkcnt hD htop
    · exact diag_step_uncounted_nonbump hX hC hG hx hpd hdx hcnt hb hD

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

/-- Surjectivity with HDiagStep narrowed to a diagonal top node at a bump child. -/
theorem translation_surj_res32
    (hG : WfCofH2.HGood3)
    (hE : WfCofH3.HEngPath) (hRS : WfCofH3.HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hBT : HDiagStepBumpTop)
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res30L hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hG (hDiagT1_of_RP (rpType_holds hG)) hE hRS hDL (hDiagStep_of_BT hBT hG) hG0 hSt (hNoSucc1_of_RP (rpType_holds hG)) hC hot hvN hlt


end

#print axioms colPath_to_uncounted_last
#print axioms diag_step_uncounted_nonbump
#print axioms diag_o_last_counted_inv
#print axioms diag_step_bump_last_counted
#print axioms hDiagStep_uncounted_nonbump
#print axioms bump_child_children_counted
#print axioms hDiagStep_of_BT
#print axioms translation_surj_res32

end Ytosk.V3Main.SeedPF

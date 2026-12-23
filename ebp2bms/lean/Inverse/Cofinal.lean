import Inverse
import Ytosk.TwoRowDiag
import Ytosk.V3StructT1
import Ytosk.WfCofL2

/-! # The two-row interval of the inverse of Ytosk.Val -/
namespace Ytosk.Inverse.Interval
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open T Relation Witness

theorem diag_step (k : Nat) : expand highM.1 (k+1) = diag2 k := expand_high _

theorem standard {M : Mat} (h : Std2 M) : Std M ∧ M ≠ SRO := by
  induction h with
  | diag k =>
    rw [← diag_step]
    exact ⟨.exp _ highM.2.1, expand_ne_SRO highM.2.1 _⟩
  | exp n _ ih => exact ⟨.exp n ih.1, expand_ne_SRO ih.1 n⟩

theorem cons2 {M : Mat} (h : Inv2 M) : Cons M ⟨o2r M, vr M⟩ := by
  have hu (i : Nat) : upg M i = none := by
    cases he : upg M i with
    | none => rfl
    | some k => exact (upg_ne_e2z he (h.row2 k)).elim
  have he (i c : Nat) : col M c ≠ bump M i := by
    intro e
    have eq : entry M 2 c = 1 := congrArg (fun p => p.2.2) e
    rw [h.row2] at eq
    contradiction
  intro i _
  constructor
  · have hc : cnt M ⟨o2r M, vr M⟩ i = o2r M := by
      funext c
      simp [cnt, he, isUpg, hu]
    simpa only [oRhs, hc] using o2r_eq M i
  · change vr M i = _
    rw [vr]
    simp only [vRhs, h.row2 i, if_true, hu]
    cases par M 1 i <;> rfl

theorem val2 {M : Mat} (h : Std2 M) : Val M (ev2r M) := by
  have hi := std2_inv2 h
  obtain ⟨rk, hr⟩ := rk_std (standard h).1 (standard h).2
  exact ⟨_, rk, cons2 hi, hr, root_eq_roots (fun i _ => single_o2r hi.g2 i) hi.rd⟩

theorem high_step (k : Nat) : Std2 (expand highM.1 k) := by
  cases k with
  | zero => exact Std2.exp (M := diag2 0) 0 (.diag 0)
  | succ k => rw [diag_step]; exact .diag k

theorem diag_roots (k : Nat) : roots (diag2 k) = [0] := by
  apply eq_of_sorted_mem _ _ (roots_sorted _) (by simp)
  intro i
  rw [mem_roots, diag2_length, List.mem_singleton]
  constructor
  · rintro ⟨hi, he⟩
    rw [col, diag2_getD (Nat.le_of_lt_succ hi)] at he
    exact congrArg Prod.fst he
  · rintro rfl
    exact ⟨by omega, diag2_getD (Nat.zero_le _)⟩

theorem diag_val (k : Nat) :
    ev2r (diag2 k) = if k = 0 then one else psi z (psi (nT k) z z) z := by
  rw [ev2r_roots, diag_roots, List.map_singleton, sumN_singleton (single_o2r (inv2_diag2 k).g2 _),
    diag2_o2r k 0 (Nat.zero_le _)]
  cases k <;> rfl

theorem nT_nat (k : Nat) : nT k = natT k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nT_succ, ih]
    change app (natT k) one = natT (k+1)
    clear ih
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (psi z z) ih

theorem high_fs (k : Nat) :
    readTerm (exbOT.step high k).1 = psi z (psi (nT k) z z) z := by
  have hi : Term.idx high.1 k = Term.numeral k := by
    rw [Term.idx, if_neg (by decide)]
  have f : Term.fs (Term.psi Term.tw .nil) (Term.numeral k) = Term.psi (Term.numeral k) .nil := by
    have h : Term.fs Term.tw (Term.numeral k) = Term.numeral k := by
      rw [Term.fs_psi_of_one_numeral (b := Term.t1) (by decide)]
      have e : Term.fs Term.t1 .nil = .nil := by rw [Term.fs]; rfl
      rw [e]; rfl
    rw [Term.fs]
    simp [Term.dom, h, Term.psi, Term.tw, Term.t1] at *
  change readTerm (Term.fs high.1 (Term.idx high.1 k)) = _
  rw [hi]
  change readTerm (Term.fs (Term.cons .nil (Term.psi Term.tw .nil) .nil) _) = _
  rw [Term.fs]
  have d : Term.dom (Term.psi Term.tw .nil) = Term.tw := by decide
  rw [nT_nat, ← read_num]
  simp only [d, f]
  rfl

/-- The endpoint has the same approximants after the first one. -/
theorem high_match (k : Nat) :
    Val (expand highM.1 (k+2)) (readTerm (exbOT.step high (k+1)).1) := by
  have h := val2 (.diag (k+1))
  rw [diag_val, if_neg (Nat.succ_ne_zero k)] at h
  rw [diag_step, high_fs]; exact h

theorem high_lt (n : Nat) : ev2r (expand highM.1 n) < readTerm high.1 := by
  cases n with
  | zero => exact z_lt_psi _ _ _
  | succ n =>
    rw [diag_step, diag_val]
    cases n with
    | zero => decide
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), ← high_fs]
      exact (source_reach high (exbOT.step high (n+1))).mp (.single ⟨(by intro h; cases h), n+1, rfl⟩)

theorem high_cof {t : T} (hot : isOT t = true) (hlt : t < readTerm high.1) :
    ∃ n, t ≤ ev2r (expand highM.1 n) := by
  let a := stateOf t hot (lt_trans hlt (val_lt_Om1 high_val))
  have ea : readTerm a.1 = t := read_write t
  rw [← ea] at hlt ⊢
  obtain ⟨k, hk⟩ := Term.exbOT_exists_le_step high (by intro h; cases h) a.2.1
    ((read_lt _ _).mp hlt)
  have h := (read_le _ _).mpr hk
  cases k with
  | zero =>
    refine ⟨2, le_trans h ?_⟩
    rw [high_fs, diag_step, diag_val]; decide
  | succ k =>
    exact ⟨k+2, by rw [val_unique (val2 (high_step _)) (high_match k)]; exact h⟩


/-- Adapted from V3Order.reach_of_seqlex. The BM4 well-founded relation
supplies induction independently of any evaluation theorem. -/
theorem reach_lex (a b : trio.State) (hBE : b.1 ≠ []) (hlt : TRIO.seqlex b.1 a.1) :
    TransGen trio.Rel b a := by
  induction a using WellFounded.induction bm4_wf with
  | h a ih =>
  let A := a.1
  let B := b.1
  have hA : Std A := a.2.1
  have hB : Std B := b.2.1
  change B ≠ [] at hBE
  change TRIO.seqlex B A at hlt
  have hAE : A ≠ [] := by
    intro he
    rw [he] at hlt
    generalize B = C at hBE hlt
    cases C <;> simp [TRIO.seqlex] at hBE hlt
  have hAs : TRIO.ST_TS A := (std_stts hA).resolve_left hAE
  have hBs : TRIO.ST_TS B := (std_stts hB).resolve_left hBE
  have hne : B ≠ A := by intro e; rw [e] at hlt; exact seqlex_irrefl _ hlt
  have holt := (TRIO.olt_ST_iff_seqlex hBs hAs hne).mpr hlt
  obtain ⟨n, hn, hle⟩ := TRIO.trio_cofinality hAs hBs holt
  have hl : 2 ≤ A.length := by
    by_contra hl
    have h1 : A = [(0, 0, 0)] :=
      TRIO.Wset.stts_len_one hAs (by have := TRIO.stps_len_pos hAs; omega)
    have hh := TRIO.stps_head hBs
    rw [h1] at hlt
    generalize B = C at hBE hh hlt
    match C, hBE, hh with
    | b :: B', _, hh =>
      simp only [List.headD_cons] at hh
      subst hh
      rw [TRIO.seqlex_cons_cons] at hlt
      rcases hlt with h | ⟨_, h⟩
      · simp [TRIO.collt] at h
      · cases B' with
        | nil => exact h rfl
        | cons _ _ => exact h
  have hC : trio.Rel (trio.step a n) a := ⟨hAE, n, rfl⟩
  have hCs : TRIO.ST_TS (expand A n) := by
    rw [expand_eq_oper A n hl]; exact TRIO.ST_TS.oper hAs hn
  rw [← expand_eq_oper A n hl] at hle
  rcases hle with hlt' | heq
  · have hneC : B ≠ expand A n := by intro e; rw [e] at hlt'; exact TRIO.Three.olt_irrefl _ hlt'
    have := (TRIO.olt_ST_iff_seqlex hBs hCs hneC).mp hlt'
    exact TransGen.tail (ih _ hC this) hC
  · rw [show b = trio.step a n from Subtype.ext (eq_of_translate_eq hBs hCs heq)]
    exact TransGen.single hC


theorem reach_total (A B : trio.State) :
    B = A ∨ TransGen trio.Rel B A ∨ TransGen trio.Rel A B := by
  by_cases he : B.1 = []
  · by_cases ha : A.1 = []
    · exact .inl (Subtype.ext (he.trans ha.symm))
    · exact .inr (.inl (reach_empty A B ha he))
  by_cases ha : A.1 = []
  · exact .inr (.inr (reach_empty B A he ha))
  rcases TRIO.seqlex_total B.1 A.1 with e | h | h
  · exact .inl (Subtype.ext e)
  · exact .inr (.inl (reach_lex A B he h))
  · exact .inr (.inr (reach_lex B A ha h))

def Inside (A : trio.State) := A = highM ∨ Std2 A.1

theorem down {A B : trio.State} (ha : Inside A) (h : trio.Rel B A) :
    Std2 B.1 := by
  obtain ⟨_, n, rfl⟩ := h
  rcases ha with rfl | ha
  · exact high_step n
  · exact .exp n ha

theorem desc {A B : trio.State} (ha : Inside A) (h : trio.Rel B A)
    {x y : T} (hx : Val A.1 x) (hy : Val B.1 y) : y < x := by
  rw [val_unique hy (val2 (down ha h))]
  obtain ⟨hne, n, rfl⟩ := h
  rcases ha with rfl | ha
  · rw [val_unique hx high_val]; exact high_lt n
  · rw [val_unique hx (val2 ha)]
    exact (twoRow_desc_inv (List.length_pos_iff.mpr hne) (std2_inv2 ha) n).2

theorem smaller {A B : trio.State} (ha : Inside A) (h : TransGen trio.Rel B A)
    {x y : T} (hx : Val A.1 x) (hy : Val B.1 y) : y < x := by
  induction h generalizing x with
  | single hr => exact desc ha hr hx hy
  | tail _ hr ih =>
    have hc := down ha hr
    exact lt_trans (ih (.inr hc) (val2 hc)) (desc ha hr hx (val2 hc))

theorem unique {A B : trio.State} (ha : Inside A) (hb : Inside B)
    {x : T} (hx : Val A.1 x) (hy : Val B.1 x) : B = A := by
  rcases reach_total A B with h | h | h
  · exact h
  · exact (lt_irrefl _ (smaller ha h hx hy)).elim
  · exact (lt_irrefl _ (smaller hb h hy hx)).elim

/-- Distinct positive copy counts have distinct values. Thus any
representation by natural indices necessarily uses unbounded indices. -/
theorem large_index {M : Mat} {r : Nat} (h : Std2 M) (hM : 2 ≤ M.length)
    (hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0))
    (hr : par M (TRIO.srow M (M.length - 1)) (M.length - 1) = some r)
    (F : Nat → T) (he : ∀ n, 2 ≤ n → ∃ j, ev2r (expand M n) = F j) (k : Nat) :
    ∃ n j, k ≤ j ∧ ev2r (expand M n) = F j := by
  choose f hf using fun m : Nat => he (m+2) (by omega)
  have hrx := par_lt M _ _ _ hr
  have len (n : Nat) : (expand M n).length = r + n * (M.length - 1 - r) := by
    rw [expand_eq_gexp M n hM hz hr, TRIO.gexp_length (by omega)]
  have hi : Function.Injective f := by
    intro i j hij
    have hh : ev2r (expand M (i+2)) = ev2r (expand M (j+2)) := by rw [hf, hf, hij]
    let A : trio.State := ⟨M, standard h⟩
    have e := unique (A := trio.step A (i+2)) (B := trio.step A (j+2))
      (.inr (.exp _ h)) (.inr (.exp _ h)) (val2 (.exp _ h)) (by change Val _ (ev2r (expand M (i+2))); rw [hh]; exact val2 (.exp _ h))
    have el : (expand M (j+2)).length = (expand M (i+2)).length := congrArg (fun X : trio.State => X.1.length) e
    rw [len, len] at el
    have := Nat.eq_of_mul_eq_mul_right (show 0 < M.length - 1 - r by omega) (Nat.add_left_cancel el)
    omega
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hi).exists_gt k
  exact ⟨_, _, hm.le, hf m⟩


/-- The root calculation from TwoRowZ4.twoRow_desc_t0_root, retaining
the exact fundamental sequence identity before taking the strict bound. -/
theorem root_fs {M : Mat} {r n : Nat} (hM : 2 ≤ M.length)
    (hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0))
    (hr : par M (TRIO.srow M (M.length - 1)) (M.length - 1) = some r)
    (ht0 : TRIO.srow M (M.length - 1) = 0) (hG : Good2 M)
    (hr1 : TRIO.r1ok M) (hz0 : TRIO.z0ok M) (hRD : RootsDec M) (h00 : entry M 0 0 = 0)
    (hrn : par M 0 r = none) (hn : 2 ≤ n) :
    ev2r (expand M n) = fs (ev2r M) (natT n) := by
  have hx : M.length - 1 + 1 = M.length := by omega
  have hr0 : par M 0 (M.length - 1) = some r := by have h := hr; rw [ht0] at h; exact h
  have hrx := par_lt M 0 _ r hr0
  have hA : Anc0 M r (M.length - 1) := Anc0.step hr0 (Anc0.refl r)
  have hx1 : entry M 1 (M.length - 1) = 0 := by
    unfold TRIO.srow at ht0
    split_ifs at ht0 with h1 h2
    change ¬ 0 < (M.getD (M.length - 1) (0, 0, 0)).2.1 at h2
    show (M.getD (M.length - 1) (0, 0, 0)).2.1 = 0
    omega
  have hgexp := expand_eq_gexp_t0 M n hM hz hr ht0
  have hF : F1 (TRIO.gexp M r (M.length - 1 - r) 0 0 n) := by
    rw [← hgexp]; exact F1_expand hr1 hz0 hM n
  have hroots0 := roots_split hx hA (col_zero_of_top hz0 h00 (by omega) hrn)
  have hr0c := col_zero_of_top hz0 h00 (by omega) hrn
  rw [hgexp]
  obtain ⟨Lb, hLbd⟩ : ∃ Lb, Lb = M.length - 1 - r := ⟨_, rfl⟩
  rw [← hLbd] at hF ⊢
  have hlen : r + Lb + 1 = M.length := by omega
  have hLb : 0 < Lb := by omega
  have hxe : r + Lb = M.length - 1 := by omega
  rw [← hxe] at hA hr0 hx1
  set N := TRIO.gexp M r Lb 0 0 n with hN
  have hlenN : N.length = r + n * Lb := TRIO.gexp_length hlen
  have he0 : entry M 0 r = 0 := by unfold entry; unfold col at hr0c; rw [hr0c]; rfl
  have he1 : entry M 1 r = 0 := by unfold entry; unfold col at hr0c; rw [hr0c]; rfl
  have he2 : entry M 2 r = 0 := by unfold entry; unfold col at hr0c; rw [hr0c]; rfl
  have hR : CopyRootsLow N r Lb n := by
    intro k hk p hp
    have h0 : entry N 0 (r + (k * Lb + 0)) = 0 := by
      rw [hN, entry0_gexp_mir hlen hk hLb]; simp [he0]
    have := ((par0_spec _).mp hp).2.1; omega
  have hvz : vr M r = z := by unfold vr; rw [if_pos he1]
  set b := bst M r (r + Lb) with hb
  have hcopy : ∀ k, k < n → o2r N (r + k * Lb) = psi z b z := by
    intro k hk
    rw [show r + k * Lb = r + (k * Lb + 0) by omega, o2r_gexp_copy_t0 hlen hLb hA hR hF hk 0 hLb,
      o2r_gexp_r_t0 hlen hLb hA hR hF hG (by omega) hr0, hvz]
  have hoM : o2r M r = psi z (app b one) z := by rw [o2r_r_succ hG hlen hr0 hx1, hvz]
  -- the roots of `N`
  set R := (roots M).filter (fun c => decide (c < r)) with hRd
  have hroots : roots N = R ++ (List.range n).map (fun k => r + k * Lb) := by
    apply eq_of_sorted_mem _ _ (roots_sorted N)
    · rw [List.pairwise_append]
      refine ⟨List.Pairwise.filter _ (roots_sorted M), ?_, ?_⟩
      · apply List.Pairwise.map _ _ List.pairwise_lt_range
        intro a c hac; have := Nat.mul_lt_mul_of_pos_right hac hLb; omega
      · intro a ha c hc
        rw [hRd, List.mem_filter] at ha
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
        simp at ha; omega
    intro c
    rw [mem_roots, List.mem_append, hRd, List.mem_filter, mem_roots, List.mem_map]
    constructor
    · rintro ⟨hcl, hc0⟩
      rcases Nat.lt_or_ge c r with h1 | h1
      · left
        refine ⟨⟨by omega, ?_⟩, by simpa using h1⟩
        unfold col at hc0 ⊢; rw [hN, TRIO.gexp_getD_low hlen h1] at hc0; exact hc0
      · right
        rw [hlenN] at hcl
        obtain ⟨k, q, hk, hq, rfl⟩ := TRIO.gexp_pos_decomp (j0 := r) (n := n) (p := c) hLb h1 hcl
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; exact ⟨k, List.mem_range.mpr hk, by omega⟩
        · exfalso
          unfold col at hc0; rw [hN, TRIO.gexp_getD_mir hlen hk hq] at hc0
          have h2 := congrArg Prod.fst hc0
          have h3 := anc0_interval hA (r + q) (by omega) (by omega)
          simp only [Nat.mul_zero, Nat.add_zero] at h2
          rw [← entry_eq] at h2
          omega
    · rintro (⟨⟨hcl, hc0⟩, hcr⟩ | ⟨k, hk, rfl⟩)
      · simp at hcr
        refine ⟨by omega, ?_⟩
        unfold col at hc0 ⊢; rw [hN, TRIO.gexp_getD_low hlen hcr]; exact hc0
      · have hk' := List.mem_range.mp hk
        refine ⟨?_, ?_⟩
        · rw [hlenN]; have := Nat.mul_lt_mul_of_pos_right hk' hLb; omega
        · unfold col
          rw [hN, show r + k * Lb = r + (k * Lb + 0) by omega, TRIO.gexp_getD_mir hlen hk' hLb]
          rw [← entry_eq, ← entry_eq, ← entry_eq]
          simp [he0, he1, he2]
  -- values of the old roots
  have hNtake : N.take r = M.take r := by
    rw [hN]; unfold TRIO.gexp; exact List.take_left' (by rw [List.length_take]; omega)
  have heN0 : entry N 0 r = 0 := by
    have := entry0_gexp_mir (M := M) (Lb := Lb) (d0 := 0) (d1 := 0) (k := 0) (q := 0) hlen
      (show 0 < n by omega) hLb
    simp at this; rw [hN, this, he0]
  have hRv : R.map (o2r N) = R.map (o2r M) := by
    apply List.map_congr_left
    intro c hc
    rw [hRd, List.mem_filter] at hc
    have hcr : c < r := by simpa using hc.2
    rw [← o2r_take_low heN0 c hcr, hNtake, o2r_take_low he0 c hcr]
  have hCv : ((List.range n).map (fun k => r + k * Lb)).map (o2r N) = List.replicate n (psi z b z) := by
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp]
    exact hcopy i (by simpa using h1)
  -- the sums
  set A := R.map (o2r M) with hAd
  have hdM : (A ++ [o2r M r]).Pairwise (fun a b => b ≤ a) := by
    have := hRD; unfold RootsDec at this
    rw [hroots0, List.map_append] at this; exact this
  have hdM' := List.pairwise_append.mp hdM
  have hsA : ∀ t ∈ A, Single t := by
    intro t ht; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact single_o2r hG i
  have hYot : isOT (psi z (app b one) z) = true := by rw [← hoM]; exact hG.ot r
  have hcot : isOT (psi z b z) = true := by
    have h1 := isOT_arg hYot
    rw [isOT_psi_iff]; refine ⟨isOT_sub hYot, isOT_app_left h1, rfl, z_le _, ?_⟩
    intro q hq
    have h2 := comps_lt hYot q (by rw [comps_app]; exact List.mem_append_left _ hq)
    exact comps_lt_prefix hq h2
  have hfs := fs_ot_lt hYot ⟨isOT_natT n, by rw [cof_succ_arg]; exact ⟨n, rfl⟩⟩
  rw [fs_succ_arg] at hfs
  have hcle : psi z b z ≤ psi z (app b one) z := by
    rcases n with _ | n
    · omega
    · have : psi z b z ≤ mulT (psi z b z) (n + 1) := by
        show psi z b z ≤ app (psi z b z) (mulT (psi z b z) n)
        exact le_app_self _ _
      exact le_trans this (le_of_lt hfs.2)
  have hdN : (A ++ List.replicate n (psi z b z)).Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_append]
    refine ⟨hdM'.1, List.pairwise_replicate.mpr (Or.inr (le_refl _)), fun a ha c hc => ?_⟩
    rw [List.eq_of_mem_replicate hc]
    have := hdM'.2.2 a ha _ (List.mem_singleton_self _)
    rw [hoM] at this
    exact le_trans hcle this
  have hsN : ∀ t ∈ A ++ List.replicate n (psi z b z), Single t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hsA t ht
    · rw [List.eq_of_mem_replicate ht]; exact ⟨hcot, _, _, rfl⟩
  have hsM : ∀ t ∈ A ++ [o2r M r], Single t := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hsA t ht
    · rw [List.mem_singleton] at ht; subst ht; exact single_o2r hG r
  obtain ⟨_, hNsum⟩ := sumN_dec _ hsN hdN
  obtain ⟨_, hAsum⟩ := sumN_dec _ hsA hdM'.1
  have eN : ev2r N = app (sumN A) (mulT (psi z b z) n) := by
    rw [ev2r_roots, hroots, List.map_append, hRv, hCv]
    apply eq_of_summands
    rw [hNsum, summands_app, hAsum, summands_mulT_eq ⟨z, b, rfl⟩]
  have eM : ev2r M = app (sumN A) (o2r M r) := by
    rw [ev2r_roots, hroots0, List.map_append]
    exact sumN_snoc_dec hsM hdM
  rw [eN, eM, hoM, fs_app _ (by simp), fs_succ_arg]

def before (M : Mat) (ρ : Nat) : T :=
  sumN (((roots M).filter fun i => decide (i < ρ)).map (o2r M))

theorem last_root {M N : Mat} {x ρ : Nat} (hx : x + 1 = M.length)
    (hρ : Anc0 M ρ x) (hρ0 : col M ρ = (0,0,0)) (hi : Inv2 N)
    (he : roots N = roots M)
    (hoff : ∀ c ∈ roots M, c < ρ → o2r N c = o2r M c) :
    ev2r N = app (before M ρ) (o2r N ρ) := by
  have hr := he.trans (roots_split hx hρ hρ0)
  have hs : ∀ t ∈ (roots N).map (o2r N), Single t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact single_o2r hi.g2 i
  have hd := hi.rd
  unfold RootsDec at hd
  rw [ev2r_roots]
  rw [hr, List.map_append, List.map_singleton] at hd hs ⊢
  rw [sumN_snoc_dec hs hd]
  unfold before
  congr 2
  apply List.map_congr_left
  intro c hc
  rw [List.mem_filter] at hc
  exact hoff c hc.1 (by simpa using hc.2)

theorem top_le {M : Mat} {ρ r x : Nat} (hp : par M 0 ρ = none)
    (ha : Anc0 M ρ x) (hr : Anc0 M r x) : ρ ≤ r := by
  rcases anc0_total hr ha with h | h
  · cases h with
    | refl => exact le_rfl
    | step he _ => rw [he] at hp; cases hp
  · exact h.le

theorem gam_lower {b μ : T} (hc : cof b = .big μ) (seed : T) {k j : Nat} (h : k ≤ j) :
    gam μ b k ≤ gamS μ b seed j := by
  induction k generalizing j with
  | zero => exact z_le _
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [gam, gamS]
      exact psi_arg_le (fs_le_of_le hc (ih (by omega)))

theorem pre {M : Mat} (hi : Inv2 M) (hM : 2 ≤ M.length) :
    ∀ h p s y, Anc0 M p (M.length - 1) → par M 0 p = some h → o2r M p = psi s y z →
      lt (bst M h p) y = true → lt (psi (vr M h) z z) (psi s y z) = true →
      bst M h p ≠ z → ∃ rest, y = app (bst M h p) rest ∧ rest ≠ z := by
  intro h p s y hp hph hc h1 h2 h3
  have hpl : p < M.length := by have := hp.le; omega
  obtain ⟨hhi, hlo⟩ := hi.hi h p s y hpl hph hc h3 h1 h2
  refine ⟨loP s y, ?_, hlo⟩
  have := hiP_loP s y; rw [hhi] at this; exact this.symm

theorem t1_fs {M : Mat} {r : Nat} (h : Std2 M) (hM : 2 ≤ M.length)
    (hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0))
    (hr : par M (TRIO.srow M (M.length - 1)) (M.length - 1) = some r)
    (ht : TRIO.srow M (M.length - 1) = 1) (hb : 0 < entry M 1 (M.length - 1))
    (hq0 : 0 < entry M 0 (M.length - 1)) (hcol : col M (M.length - 1) ≠ (0,0,0))
    (k : Nat) : ∃ n, fs (ev2r M) (natT k) ≤ ev2r (expand M n) := by
  have hi := std2_inv2 h
  have hx : M.length - 1 + 1 = M.length := by omega
  obtain ⟨ρ, ha, hp⟩ := top_anc M (M.length - 1)
  have hc := col_zero_of_top hi.z0 hi.e00 (by have := ha.le; omega) hp
  have h1 : par M 1 (M.length - 1) = some r := by rwa [ht] at hr
  obtain ⟨q, hq⟩ := par0_some_of (M := M) (show 0 < M.length - 1 by omega)
    (by rw [hi.e00]; exact hq0)
  let b := argOf (o2r M r)
  let seed := o2r (expand M 1) r
  let F := fun j => app (before M ρ) (fsD (o2r M ρ) (gamS (vr M r) b seed j))
  have he : ∀ n, 2 ≤ n → ∃ j, ev2r (expand M n) = F j := by
    intro n hn
    have e := last_root hx ha hc (inv2_expand_all hi n)
      (roots_expand_t1 hM hz hr (by omega) (by omega) hcol) (by
        intro c _ hlt
        apply o2r_expand_off hM hz hr (by omega) hn c (by have := ha.le; omega)
        exact fun hu => (Nat.not_le.mpr hlt) (top_le hp ha hu))
    rw [e]
    by_cases heq : q = r
    · subst q
      obtain ⟨j, hj, _⟩ := twoRow_qr_PRE hM hz hr ht hi.g2 hb hi.r1 hi.z0 hq (pre hi hM) n hn ρ ha
      exact ⟨j, congrArg (app (before M ρ)) hj⟩
    · have hqμ := vr_lt_of_ne hi.g2 (by omega) h1 hb hq heq
      have hs : ∀ a', ¬ lt (vr M r) a' = true → isOT (psi a' b z) = true →
          SeedOK a' b (vr M r) seed := by
        intro a' ha' hot
        unfold seed
        rw [expand_n1 hM hz hr]
        exact seed_of_drop hM hi.g2 hi.hi hi.fc h1 hb a' ha' hot
      have hj := (twoRow_chain_PRE hM hz hr ht hi.g2 hb hq hqμ
        (fun m _ => F1_expand hi.r1 hi.z0 hM m) hs (pre hi hM) n hn).2 ρ ha
      exact ⟨n-2, congrArg (app (before M ρ)) hj⟩
  obtain ⟨n, j, hj, heq⟩ := large_index h hM hz hr F he k
  obtain ⟨B, hv, _, hco, _, hup⟩ := twoRow_shape hi.g2 hx h1 hb
  obtain ⟨_, _, hd⟩ := hup ρ ha (top_le hp ha (anc0_of_par M 1 r _ h1))
  have eb : b = B := by unfold b; rw [hv]; rfl
  refine ⟨n, ?_⟩
  rw [last_root hx ha hc hi rfl (fun _ _ _ => rfl), fs_app _ hd.ne_z, heq]
  unfold F
  rw [eb]
  rcases hd.fs_le_fsD (gam_lower hco seed hj) with lt | eq
  · exact .inl ((app_lt_app_left_iff _).mpr lt)
  · rw [eq]


theorem t0_fs {M : Mat} {r g : Nat} (h : Std2 M) (hM : 2 ≤ M.length)
    (hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0))
    (hr : par M (TRIO.srow M (M.length - 1)) (M.length - 1) = some r)
    (ht : TRIO.srow M (M.length - 1) = 0) (hb : entry M 1 (M.length - 1) = 0)
    (hg : par M 0 r = some g) (hcol : col M (M.length - 1) ≠ (0,0,0))
    (k : Nat) : ∃ n, fs (ev2r M) (natT k) ≤ ev2r (expand M n) := by
  have hi := std2_inv2 h
  have hx : M.length - 1 + 1 = M.length := by omega
  obtain ⟨ρ, ha, hp⟩ := top_anc M (M.length - 1)
  have hc := col_zero_of_top hi.z0 hi.e00 (by have := ha.le; omega) hp
  have h0 : par M 0 (M.length - 1) = some r := by rwa [ht] at hr
  have hrx := par_lt M 0 _ _ h0
  have hgA := anc0_up hg (anc0_of_par M 0 r _ h0)
  have hρg : Anc0 M ρ g := by
    rcases anc0_total hgA ha with h' | h'
    · cases h' with
      | refl => exact Anc0.refl _
      | step he _ => rw [he] at hp; cases hp
    · exact h'
  let L := M.length - 1 - r
  have hL : 0 < L := by unfold L; omega
  have hx' : r + L = M.length - 1 := by unfold L; omega
  have hlen : r + L + 1 = M.length := by omega
  rw [← hx'] at h0 hb
  have ha' := anc0_of_par M 0 r _ h0
  have hs := (succPath_up_t0 hlen ha' hg hi.g2 h0 hb ρ hρg).2
  let F := fun j => app (before M ρ) (fsD (o2r M ρ) (natT (j+1)))
  have he : ∀ n, 2 ≤ n → ∃ j, ev2r (expand M n) = F j := by
    intro n hn
    have e := last_root hx ha hc (inv2_expand_all hi n)
      (roots_expand_t0 hM hz hr ht hg (by omega) hcol) (by
        intro c _ hlt
        have eg := expand_eq_gexp_t0 M n hM hz hr ht
        rw [eg]
        have hF : F1 (TRIO.gexp M r L 0 0 n) := by
          unfold L; rw [← eg]; exact F1_expand hi.r1 hi.z0 hM n
        refine low_off_t0 hlen hL ha' hg hF hi hn h0 hb ?_ c (by have := ha.le; omega) ?_
        · intro d hd
          unfold L; rw [← eg]; exact par0_expand_prefix M hM (by omega) (by omega)
        · rw [hx']; exact fun hu => (Nat.not_le.mpr hlt) (top_le hp ha hu))
    obtain ⟨j, hj, _⟩ := twoRow_t0 hM hz hr ht hi.g2 hi.r1 hi.z0 hg hn (pre hi hM) ρ hρg
    exact ⟨j, e.trans (congrArg (app (before M ρ)) hj)⟩
  obtain ⟨n, j, hj, heq⟩ := large_index h hM hz hr F he k
  refine ⟨n, ?_⟩
  rw [last_root hx ha hc hi rfl (fun _ _ _ => rfl), fs_app _ hs.ne_z', heq]
  unfold F
  rw [hs.fsD_eq]
  exact .inl ((app_lt_app_left_iff _).mpr (hs.fs_mono_nat' (Nat.lt_succ_of_le hj)))

theorem approx {M : Mat} (h : Std2 M) (hne : M ≠ []) (hcol : col M (M.length - 1) ≠ (0,0,0))
    (k : Nat) : ∃ n, fs (ev2r M) (natT k) ≤ ev2r (expand M n) := by
  have hI := std2_inv2 h
  have hpos := List.length_pos_iff.mpr hne
  have hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := by
    rintro ⟨e0, e1, e2⟩
    apply hcol
    exact Prod.ext e0 (Prod.ext e1 e2)
  have hx0 : 0 < entry M 0 (M.length - 1) := by
    rcases Nat.eq_zero_or_pos (entry M 0 (M.length - 1)) with he | he
    · obtain ⟨e1, e2⟩ := hI.z0 (M.length - 1) (by omega) he
      exact (hz ⟨he, e1, e2⟩).elim
    · exact he
  have hM : 2 ≤ M.length := by
    by_contra he
    rw [show M.length - 1 = 0 by omega, hI.e00] at hx0; omega
  have ht : TRIO.srow M (M.length - 1) = if 0 < entry M 1 (M.length - 1) then 1 else 0 := by
    unfold TRIO.srow; rw [← entry_eq, ← entry_eq, hI.row2]; simp
  split at ht
  · rename_i hb
    obtain ⟨r, hr, _⟩ := hI.g2.f1 _ hb
    exact t1_fs h hM hz (r := r) (by rwa [ht]) ht hb hx0 hcol k
  · rename_i hb
    obtain ⟨r, hr⟩ := par0_some_of (M := M) (show 0 < M.length - 1 by omega)
      (by rw [hI.e00]; exact hx0)
    rw [← ht] at hr
    cases hg : par M 0 r with
    | some g => exact t0_fs h hM hz hr ht (by omega) hg hcol k
    | none =>
      refine ⟨k+2, ?_⟩
      rw [root_fs hM hz hr ht hI.g2 hI.r1 hI.z0 hI.rd hI.e00 hg (by omega)]
      have e := last_root (M := M) (x := M.length-1) (by omega)
        (anc0_of_par M 0 r _ (by rwa [ht] at hr))
        (col_zero_of_top hI.z0 hI.e00 (by have := par_lt M _ _ _ hr; omega) hg)
        hI rfl (fun _ _ _ => rfl)
      have hlen : r + (M.length-1-r) = M.length-1 := by have := par_lt M _ _ _ hr; omega
      have er := o2r_r_succ hI.g2 (show r + (M.length-1-r) + 1 = M.length by omega)
        (by rw [hlen]; rwa [ht] at hr) (by rw [hlen]; omega)
      have hs : SuccPath (o2r M r) := by
        rw [er]
        exact .base (fun he => absurd (app_eq_z he).2 (by simp [one])) (isSucc_succ _)
      rw [e, fs_app _ hs.ne_z', fs_app _ hs.ne_z']
      exact .inl ((app_lt_app_left_iff _).mpr (hs.fs_mono_nat' (by omega)))

/-- EvalCof on the interval, including the upper endpoint. -/
theorem eval_cof {A : trio.State} (ha : Inside A) {x t : T}
    (hv : Val A.1 x) (hot : isOT t = true) (hlt : t < x) :
    ∃ n y, Val (expand A.1 n) y ∧ t ≤ y := by
  rcases ha with rfl | ha
  · rw [val_unique hv high_val] at hlt
    obtain ⟨n, hn⟩ := high_cof hot hlt
    exact ⟨n, _, val2 (high_step n), hn⟩
  have hne : A.1 ≠ [] := by
    intro e; rw [e] at hv
    rw [val_unique hv val_nil] at hlt
    exact not_lt_z _ hlt
  by_cases hz : col A.1 (A.1.length - 1) = (0,0,0)
  · have h0 := val2 (Std2.exp 0 ha)
    have ho := ev2r_ot (std2_inv2 (Std2.exp 0 ha))
    refine ⟨0, _, h0, ?_⟩
    have he := expand_zero_last hne hz 0
    rw [he] at h0 ho ⊢
    rw [val_zero_last hne hz hv h0 ho] at hlt
    exact le_of_lt_app_one _ hlt
  have e := val_unique hv (val2 ha)
  have hx : isOT x = true := e.symm ▸ ev2r_ot (std2_inv2 ha)
  have hn : x ≠ z := by rintro rfl; exact T.not_lt_z _ hlt
  have he : ∃ k, t ≤ fs x (natT k) := by
    rcases cof_of_lt_Om1 x hx (val_lt_Om1 hv) hn with hc | hc
    · exact ⟨0, le_fs_of_cof_succ hc hlt _⟩
    · obtain ⟨k, hk⟩ := fs_cof_omega x hx hc t hot hlt
      exact ⟨k, .inl hk⟩
  obtain ⟨k, hk⟩ := he
  rw [e] at hk
  obtain ⟨n, hn⟩ := approx ha hne hz k
  exact ⟨n, _, val2 (.exp n ha), le_trans hk hn⟩


/-! ## The inverse on all standard terms up to and including the endpoint -/

def Below (a : exbOT.State) := readTerm a.1 ≤ readTerm high.1

theorem closed {a b : exbOT.State} (ha : Below a) (hb : exbOT.Rel b a) : Below b :=
  le_trans ((source_reach a b).mp (.single hb)).le ha

theorem upper {A : trio.State} (ha : Inside A) : evaluate A.1 ≤ readTerm high.1 := by
  rcases ha with rfl | hs
  · exact (val_unique (evaluate_val highM.2.1 highM.2.2) high_val).le
  rw [val_unique (evaluate_val A.2.1 A.2.2) (val2 hs)]
  suffices ∀ M, Std2 M → ev2r M < readTerm high.1 from (this _ hs).le
  intro M hm
  induction hm with
  | diag k => rw [← diag_step]; exact high_lt _
  | @exp M n hi ih =>
    by_cases he : M = []
    · rw [he, expand_nil']; exact z_lt_psi _ _ _
    exact lt_trans (twoRow_desc_inv (List.length_pos_iff.mpr he) (std2_inv2 hi) n).2 ih

theorem standard_value {A : trio.State} (ha : Inside A) : isOT (evaluate A.1) = true := by
  have hv := evaluate_val A.2.1 A.2.2
  rcases ha with rfl | hs
  · rw [val_unique hv high_val]; exact (read_ot _).mpr high.2.1
  · rw [val_unique hv (val2 hs)]; exact ev2r_ot (std2_inv2 hs)

theorem can_step (A : trio.State) (ha : Inside A) (t : T) (hot : isOT t = true)
    (hlt : t < evaluate A.1) : ∃ n, t ≤ evaluate (expand A.1 n) := by
  obtain ⟨n, y, hy, hn⟩ := eval_cof ha (evaluate_val A.2.1 A.2.2) hot hlt
  rw [val_unique hy (evaluate_val (.exp n A.2.1) (expand_ne_SRO A.2.1 n))] at hn
  exact ⟨n, hn⟩

theorem not_empty {A : trio.State} {t : T} (h : t < evaluate A.1) : A.1 ≠ [] := by
  intro he
  rw [he] at h
  exact not_lt_z _ h

local instance : WellFoundedRelation trio.State := ⟨trio.Rel, bm4_wf⟩

/-- The proof of cofinality makes the least suitable copy count computable.
Each recursive call follows a genuine BM4 step. -/
def descend (t : T) (hot : isOT t = true) (A : trio.State)
    (ha : Inside A) (hl : t ≤ evaluate A.1) : {B : trio.State // Inside B ∧ Val B.1 t} :=
  if he : evaluate A.1 = t then
    ⟨A, ha, he ▸ evaluate_val A.2.1 A.2.2⟩
  else
    have hlt := lt_of_le_of_ne hl (Ne.symm he)
    have hex := can_step A ha t hot hlt
    let i := Nat.find hex
    have hr : trio.Rel (trio.step A i) A := ⟨not_empty hlt, i, rfl⟩
    descend t hot (trio.step A i) (.inr (down ha hr)) (Nat.find_spec hex)
termination_by A
decreasing_by
  exact hr


/-- Both restrictions keep the original brackets and the original halting test. -/
def restrict (R : Rewrite) (P : R.State → Prop) (hp : ∀ a k, P a → P (R.step a k)) :
    Rewrite where
  State := {a : R.State // P a}
  step a k := ⟨R.step a.1 k, hp _ k a.2⟩
  halted a := R.halted a.1

section
variable {R : Rewrite} {P : R.State → Prop} {hp : ∀ a k, P a → P (R.step a k)}

theorem rel_iff {A B : (restrict R P hp).State} :
    (restrict R P hp).Rel B A ↔ R.Rel B.1 A.1 := by
  constructor
  · rintro ⟨he, k, rfl⟩
    exact ⟨he, k, rfl⟩
  · rintro ⟨he, k, h⟩
    exact ⟨he, k, Subtype.ext h⟩

theorem path_iff {A B : (restrict R P hp).State} :
    TransGen (restrict R P hp).Rel B A ↔ TransGen R.Rel B.1 A.1 := by
  constructor
  · intro h
    induction h with
    | single hr => exact .single (rel_iff.mp hr)
    | tail _ hr ih => exact .tail ih (rel_iff.mp hr)
  · suffices ∀ a b, TransGen R.Rel b a → ∀ ha : P a, ∀ hb : P b,
        TransGen (restrict R P hp).Rel ⟨b, hb⟩ ⟨a, ha⟩ from fun h => this _ _ h A.2 B.2
    intro a b h
    induction h with
    | single hr => exact fun _ _ => .single (rel_iff.mpr hr)
    | tail _ hr ih =>
      intro ha hb
      obtain ⟨he, k, rfl⟩ := hr
      exact .tail (ih (hp _ k ha) hb) (rel_iff.mpr ⟨he, k, rfl⟩)

theorem restrict_wf (hw : R.WF) : (restrict R P hp).WF :=
  (restrict R P hp).wf_of_measure _ hw (fun a => a.1) (fun _ _ h => rel_iff.mp h)

theorem restrict_rank (hw : R.WF) (A : (restrict R P hp).State) :
    Rewrite.rank (restrict_wf hw) A = Rewrite.rank hw A.1 := by
  letI : IsWellFounded R.State R.Rel := ⟨hw⟩
  letI : IsWellFounded (restrict R P hp).State (restrict R P hp).Rel := ⟨restrict_wf hw⟩
  let f : StepHom (restrict R P hp) R := ⟨fun a => a.1, id, fun _ _ => rfl, fun _ h => h⟩
  exact (f.rank_map (fun n => ⟨n, rfl⟩) (fun _ => Iff.rfl) A).symm
end

def terms : Rewrite := restrict exbOT Below (by
  intro a k ha
  by_cases he : a.1 = .nil
  · have e : exbOT.step a k = a := by
      apply Subtype.ext
      change Term.fs a.1 (Term.idx a.1 k) = a.1
      rw [he, Term.fs]
    rwa [e]
  exact closed ha ⟨he, k, rfl⟩)

def matrices : Rewrite := restrict trio Inside (by
  intro A k ha
  rcases ha with rfl | h
  · exact .inr (high_step k)
  · exact .inr (.exp k h))

theorem terms_wf : terms.WF := restrict_wf exbOT_wf
theorem matrices_wf : matrices.WF := restrict_wf bm4_wf

def convert (a : terms.State) : matrices.State :=
  let r := descend (readTerm a.1.1) ((read_ot _).mpr a.1.2.1) highM (.inl rfl)
    (by rw [val_unique (evaluate_val highM.2.1 highM.2.2) high_val]; exact a.2)
  ⟨r.1, r.2.1⟩

theorem sound (a : terms.State) : Val (convert a).1.1 (readTerm a.1.1) :=
  (descend (readTerm a.1.1) ((read_ot _).mpr a.1.2.1) highM (.inl rfl)
    (by rw [val_unique (evaluate_val highM.2.1 highM.2.2) high_val]; exact a.2)).2.2

theorem spec (a : terms.State) (M : matrices.State) :
    convert a = M ↔ Val M.1.1 (readTerm a.1.1) := by
  constructor
  · rintro rfl; exact sound a
  · intro hv
    exact Subtype.ext (unique M.2 (convert a).2 hv (sound a))

theorem injective : Function.Injective convert := by
  intro a b e
  exact Subtype.ext (Subtype.ext (read_inj (val_unique ((spec _ _).mp e) (sound b))))

theorem onto : Function.Surjective convert := by
  intro M
  have hv := evaluate_val M.1.2.1 M.1.2.2
  let a := stateOf _ (standard_value M.2) (val_lt_Om1 hv)
  have he : readTerm a.1 = evaluate M.1.1 := read_write _
  have ha : Below a := by unfold Below; rw [he]; exact upper M.2
  refine ⟨⟨a, ha⟩, (spec _ _).mpr ?_⟩
  change Val _ (readTerm a.1)
  rwa [he]

theorem reach (a b : terms.State) :
    TransGen matrices.Rel (convert b) (convert a) ↔ TransGen terms.Rel b a := by
  refine path_iff.trans (Iff.trans ?_ (path_iff.trans (source_reach a.1 b.1)).symm)
  constructor
  · exact fun h => smaller (convert a).2 h (sound a) (sound b)
  intro hl
  rcases reach_total (convert a).1 (convert b).1 with e | h | h
  · have he : b = a := injective (Subtype.ext e)
    subst b; exact (lt_irrefl _ hl).elim
  · exact h
  · exact absurd (smaller (convert b).2 h (sound b) (sound a)) hl.not_gt

theorem cofinal (a : terms.State) (c : matrices.State) (hr : matrices.Rel c (convert a)) :
    ∃ b, terms.Rel b a ∧ ReflTransGen matrices.Rel c (convert b) := by
  obtain ⟨d, rfl⟩ := onto c
  have hl := (source_reach _ _).mp (path_iff.mp ((reach a d).mp (.single hr)))
  have hne : a.1.1 ≠ .nil := by
    intro he
    rw [he, readTerm] at hl
    exact not_lt_z _ hl
  obtain ⟨n, hn⟩ := Term.exbOT_exists_le_step a.1 hne d.1.2.1 ((read_lt _ _).mp hl)
  refine ⟨terms.step a n, ⟨hne, n, rfl⟩, ?_⟩
  rcases Term.le_iff_lt_or_eq.mp hn with l | e
  · exact ((reach _ _).mpr (path_iff.mpr ((source_reach _ _).mpr
      ((read_lt _ _).mpr l)))).to_reflTransGen
  · rw [show d = terms.step a n from Subtype.ext (Subtype.ext e)]

private theorem rank_lt_path {R : Rewrite} [IsWellFounded R.State R.Rel]
    {a b : R.State} (h : TransGen R.Rel b a) :
    IsWellFounded.rank R.Rel b < IsWellFounded.rank R.Rel a := by
  induction h with
  | single hr => exact IsWellFounded.rank_lt_of_rel hr
  | tail _ hr ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel hr)

theorem rank (a : terms.State) :
    Rewrite.rank matrices_wf (convert a) = Rewrite.rank terms_wf a := by
  letI : IsWellFounded matrices.State matrices.Rel := ⟨matrices_wf⟩
  letI : IsWellFounded terms.State terms.Rel := ⟨terms_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  induction a using WellFounded.induction terms_wf with
  | h a ih =>
    refine le_antisymm ?_ ?_
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨c, hc⟩
      obtain ⟨b, hb, hbc⟩ := cofinal a c hc
      have hle : IsWellFounded.rank matrices.Rel c ≤ IsWellFounded.rank matrices.Rel (convert b) := by
        rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | l
        · rw [e]
        · exact (rank_lt_path l).le
      rw [ih _ hb] at hle
      exact Order.succ_le_of_lt (lt_of_le_of_lt hle (IsWellFounded.rank_lt_of_rel hb))
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨b, hb⟩
      have hlt := rank_lt_path ((reach a b).mpr (.single hb))
      rw [ih b hb] at hlt
      exact Order.succ_le_of_lt hlt


theorem full_rank (a : terms.State) :
    Rewrite.rank bm4_wf (convert a).1 = Rewrite.rank exbOT_wf a.1 :=
  (restrict_rank bm4_wf (convert a)).symm.trans ((rank a).trans (restrict_rank exbOT_wf a))

theorem rank_val (a : terms.State) :
    Rewrite.rank bm4_wf (convert a).1 = Term.val a.1.1 := by
  rw [full_rank, Rewrite.rank_def, Term.rank_exbOT_eq_val]

theorem full_cofinal (a : terms.State) (c : trio.State) (hr : trio.Rel c (convert a).1) :
    ∃ b : terms.State, exbOT.Rel b.1 a.1 ∧ ReflTransGen trio.Rel c (convert b).1 := by
  let C : matrices.State := ⟨c, .inr (down (convert a).2 hr)⟩
  obtain ⟨b, hb, hbc⟩ := cofinal a C (rel_iff.mpr hr)
  refine ⟨b, rel_iff.mp hb, ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | l
  · rw [show c = (convert b).1 from congrArg Subtype.val e.symm]
  · exact (path_iff.mp l).to_reflTransGen

def topTerm : terms.State := ⟨high, le_rfl⟩
def omegaTerm : terms.State := ⟨low, closed (a := high) le_rfl Witness.source⟩

theorem top_image : (convert topTerm).1 = highM :=
  unique (.inl rfl) (convert topTerm).2 high_val (sound topTerm)

theorem omega_image : (convert omegaTerm).1 = lowM := by
  have hl : Inside lowM := .inr (Std2.exp 2 (.diag 1))
  exact unique hl (convert omegaTerm).2 low_val (sound omegaTerm)

theorem not_preserves :
    ¬ ∀ a b, terms.Rel b a → matrices.Rel (convert b) (convert a) := by
  intro h
  have hr := rel_iff.mp (h topTerm omegaTerm (rel_iff.mpr Witness.source))
  rw [omega_image, top_image] at hr
  exact Witness.no_step hr

def goals : TransGoals (fun _ : Unit => terms) (fun _ => matrices)
    (fun _ _ => True) (fun _ => convert) where
  sourceEn := "extended Buchholz up to and including psi_0(Omega_omega)"
  sourceJa := "拡張ブーフホルツの psi_0(W_w) 以下"
  targetEn := "two-row standard matrices and their upper endpoint (BM4)"
  targetJa := "2行標準行列とその上端 (BM4)"
  preserves := .refuted fun h => not_preserves (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => injective h
  surjective := .proved (by
    intro _ M
    obtain ⟨a, e⟩ := onto M
    exact ⟨a, trivial, e⟩)
  cofinal := .proved (by
    intro _ a _ c hr
    obtain ⟨b, hb, hbc⟩ := cofinal a c hr
    exact ⟨b, trivial, hb, hbc⟩)
  rank := .proved fun _ => ⟨terms_wf, matrices_wf, fun a _ => rank a⟩


/-! ## Intrinsic description of the image -/

theorem outside (A : trio.State) (ho : ¬ Inside A) :
    3 ≤ A.1.length ∧ col A.1 1 = (1,1,1) := by
  have he : A.1 ≠ [] := by
    intro e
    apply ho; right; rw [e]; exact high_step 0
  have hi := (sInvX_std' A.2.1).resolve_left A.2.2
  have hh := TRIO.stps_head ((std_stts A.2.1).resolve_left he)
  have hlex : TRIO.seqlex highM.1 A.1 := by
    rcases TRIO.seqlex_total highM.1 A.1 with e | h | h
    · exact (ho (.inl (Subtype.ext e.symm))).elim
    · exact h
    have hr := reach_lex highM A he h
    apply False.elim
    apply ho
    suffices ∀ B C : trio.State, TransGen trio.Rel C B → Inside B → Inside C
        from this _ _ hr (.inl rfl)
    intro B C hp
    induction hp with
    | single h => exact fun hb => .inr (down hb h)
    | tail _ h ih => exact fun hb => ih (.inr (down hb h))
  have h1 : entry A.1 0 1 ≤ 1 ∧ entry A.1 1 1 ≤ 1 := by
    rcases Nat.eq_zero_or_pos (entry A.1 0 1) with h | h
    · rw [hi.r01 _ h, h]; decide
    obtain ⟨r, hr⟩ := par0_some_of (M := A.1) (show 0 < 1 by decide) (by rw [hi.e00]; exact h)
    have : r = 0 := by have := par_lt A.1 0 _ r hr; omega
    subst r
    have h2 := hi.r1s 1 0 hr
    rw [hi.r01 _ hi.e00] at h2
    rw [hi.r0p 1 0 hr, hi.e00]
    exact ⟨le_rfl, h2⟩
  have h2 := hi.z2 1
  change TRIO.seqlex [(0,0,0),(1,1,1)] A.1 at hlex
  generalize A.1 = M at h1 h2 hh hlex ⊢
  match M with
  | [] => cases hlex
  | p :: t =>
    simp only [List.headD_cons] at hh
    subst p
    rcases hlex with h | ⟨_, h⟩
    · simp [TRIO.collt] at h
    cases t with
    | nil => cases h
    | cons q t =>
      change q.1 ≤ 1 ∧ q.2.1 ≤ 1 at h1
      change q.2.2 ≤ 1 at h2
      rcases h with h | ⟨e, h⟩
      · simp only [TRIO.collt] at h; omega
      · exact ⟨by simp; have := List.length_pos_iff.mpr h; omega, e.symm⟩

/-- On standard matrices the third entry of the second column alone
detects the entire two-row fragment. Out-of-range entries default to zero. -/
theorem std2_test (M : Mat) : Std2 M ↔ Std M ∧ entry M 2 1 = 0 := by
  constructor
  · exact fun h => ⟨(standard h).1, (std2_inv2 h).row2 1⟩
  rintro ⟨hs, he⟩
  have hn : M ≠ SRO := by
    intro e; subst M; exact absurd he (by decide)
  let A : trio.State := ⟨M, hs, hn⟩
  by_cases ha : Inside A
  · rcases ha with e | h
    · change entry A.1 2 1 = 0 at he
      rw [e] at he
      exact absurd he (by decide)
    · exact h
  · have hc : (col A.1 1).2.2 = 0 := he
    rw [(outside A ha).2] at hc
    contradiction

theorem std2_iff (M : Mat) : Std2 M ↔ Std M ∧ ∀ j, entry M 2 j = 0 :=
  ⟨fun h => ⟨(standard h).1, (std2_inv2 h).row2⟩,
   fun h => (std2_test M).mpr ⟨h.1, h.2 1⟩⟩

theorem image (M : Mat) :
    (∃ a : terms.State, (convert a).1.1 = M) ↔ M = highM.1 ∨ (Std M ∧ ∀ j, entry M 2 j = 0) := by
  rw [← std2_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rcases (convert a).2 with h | h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr h
  · rintro (rfl | h)
    · exact ⟨topTerm, congrArg Subtype.val top_image⟩
    obtain ⟨a, ha⟩ := onto ⟨⟨M, standard h⟩, .inr h⟩
    exact ⟨a, by rw [ha]⟩


/-! ## Agreement with the original budgeted search, starting at SRO -/

private theorem lift_search {M N : Mat} {t : T} {n : Nat}
    (he : ¬ (M ≠ SRO ∧ evaluate M = t)) (hn : t ≤ evaluate (expand M n))
    (ih : ∀ i, i ≤ n → t ≤ evaluate (expand M i) → ∃ k, searchFrom t (expand M i) k = some N) :
    ∃ k, searchFrom t M k = some N := by
  have h : nextIndex t M (n+1) ≠ none := by
    intro e
    exact List.find?_eq_none.mp e n (List.mem_range.mpr (Nat.lt_succ_self n)) (decide_eq_true hn)
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
  unfold nextIndex at hi
  have hl := List.mem_range.mp (List.mem_of_find?_eq_some hi)
  obtain ⟨k, hk⟩ := ih i (by omega) (of_decide_eq_true (List.find?_some (p := fun k => decide (t ≤ evaluate (expand M k))) hi))
  have hh : nextIndex t M (n+1+k) = some i := by
    unfold nextIndex
    rw [List.range_add, List.find?_append, hi]
    rfl
  refine ⟨n+k+1, ?_⟩
  rw [show n+1+k = n+k+1 by omega] at hh
  rw [searchFrom, if_neg he, hh, Nat.add_comm n k]
  exact searchFrom_mono hk n

theorem search_inside (a : terms.State) (A : trio.State) (ha : Inside A)
    (hl : readTerm a.1.1 ≤ evaluate A.1) :
    ∃ k, searchFrom (readTerm a.1.1) A.1 k = some (convert a).1.1 := by
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    rcases eq_or_lt_of_le hl with e | hlt
    · have hv := evaluate_val A.2.1 A.2.2
      rw [← e] at hv
      have he := unique ha (convert a).2 hv (sound a)
      exact ⟨1, by rw [searchFrom, if_pos ⟨A.2.2, e.symm⟩, he]⟩
    obtain ⟨n, hn⟩ := can_step A ha _ ((read_ot _).mpr a.1.2.1) hlt
    apply lift_search (fun h => hlt.ne h.2.symm) hn
    intro i _ hi
    have hr : trio.Rel (trio.step A i) A := ⟨not_empty hlt, i, rfl⟩
    exact ih _ hr (.inr (down ha hr)) hi

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem first_values : readTerm high.1 < evaluate (Mlen 3) ∧
    readTerm high.1 < evaluate (Mlen 4) := by decide

theorem search_total (a : terms.State) : ∃ k, search a.1 k = some (convert a).1.1 := by
  have htop : readTerm a.1.1 ≤ evaluate highM.1 := by
    rw [val_unique (evaluate_val highM.2.1 highM.2.2) high_val]
    exact a.2
  have h3 := lt_of_le_of_lt a.2 first_values.1
  have h4 := lt_of_le_of_lt a.2 first_values.2
  have hnil (ht : readTerm a.1.1 ≤ evaluate []) :
      ∃ k, searchFrom (readTerm a.1.1) [] k = some (convert a).1.1 :=
    search_inside a (trio.step highM 0) (.inr (high_step 0)) ht
  unfold search
  apply lift_search (n := 1) (fun h => h.1 rfl) h4.le
  intro i hi hl
  interval_cases i
  · exact search_inside a (trio.step highM 1) (.inr (high_step 1)) hl
  · change ∃ k, searchFrom _ (Mlen 4) k = _
    apply lift_search (n := 1) (fun h => h4.ne h.2.symm) h3.le
    intro j hj hjl
    interval_cases j
    · exact hnil hjl
    · change ∃ k, searchFrom _ (Mlen 3) k = _
      apply lift_search (n := 1) (fun h => h3.ne h.2.symm) htop
      intro l hle hll
      interval_cases l
      · exact hnil hll
      · exact search_inside a highM (.inl rfl) hll

theorem search_iff (a : terms.State) (M : Mat) :
    (∃ k, search a.1 k = some M) ↔ (convert a).1.1 = M := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj⟩ := search_total a
    have h1 := searchFrom_mono hk j
    have h2 := searchFrom_mono hj k
    rw [Nat.add_comm] at h2
    exact Option.some.inj (h2.symm.trans h1)
  · rintro rfl; exact search_total a


/-- Executable entry point. Outside this closed interval or for a
nonstandard input, no matrix is returned. -/
def run? (x : Term) : Option Mat :=
  if h : Term.OT x ∧ x < Term.tW ∧ readTerm x ≤ readTerm high.1 then
    some (convert ⟨⟨x, h.1, h.2.1⟩, h.2.2⟩).1.1
  else none

theorem run_spec (a : terms.State) : run? a.1.1 = some (convert a).1.1 := by
  unfold run?
  rw [dif_pos ⟨a.1.2.1, a.1.2.2, a.2⟩]
  rfl

theorem run_iff {x : Term} {M : Mat} : run? x = some M ↔
    (M = highM.1 ∨ Std2 M) ∧ Val M (readTerm x) := by
  constructor
  · unfold run?
    split
    · rename_i h
      let a : terms.State := ⟨⟨x, h.1, h.2.1⟩, h.2.2⟩
      intro he
      have e : (convert a).1.1 = M := Option.some.inj he
      rw [← e, std2_iff]
      exact ⟨(image _).mp ⟨a, rfl⟩, sound a⟩
    · simp
  · rintro ⟨hm, hv⟩
    rw [std2_iff] at hm
    obtain ⟨a, rfl⟩ := (image _).mpr hm
    rw [← read_inj (val_unique (sound a) hv)]
    exact run_spec a

section
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

def toAll (a : terms.State) := embed (convert a).1

def goalsAll : TransGoals (fun _ : Unit => terms) (fun _ => bmsAllL 2)
    (fun _ _ => True) (fun _ => toAll) where
  sourceEn := goals.sourceEn
  sourceJa := goals.sourceJa
  targetEn := "all three-row matrices"
  targetJa := "全ての3行行列"
  preserves := .refuted fun h => not_preserves fun a b hr =>
    rel_iff.mpr (reflect_step (h () a b trivial trivial hr))
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    apply rel_iff.mpr
    exact reflect_step ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ e => injective (Subtype.ext (embed_injective e))
  surjective := .refuted (by
    intro h
    obtain ⟨a, _, he⟩ := h () (asBms SRO)
    exact embed_ne_sro (convert a).1 he)
  cofinal := .proved (by
    rintro _ a _ _ ⟨hne, n, rfl⟩
    let C := trio.step (convert a).1 (n+1)
    have he : embed C = (bmsAllL 2).step (toAll a) n := expand_bridge (convert a).1.2.1 n
    have hs : trio.Rel C (convert a).1 := reflect_step ⟨hne, n, he⟩
    obtain ⟨b, hb, hr⟩ := full_cofinal a C hs
    rw [← he]
    exact ⟨b, trivial, rel_iff.mpr hb, embed_reach hr⟩)
  rank := .proved fun _ => ⟨terms_wf, bmsAllL_wf 2, fun a _ =>
    (bm4_rank (convert a).1).symm.trans ((restrict_rank bm4_wf (convert a)).symm.trans (rank a))⟩

end

#print axioms goals
#print axioms goalsAll
#print axioms eval_cof
#print axioms full_cofinal
#print axioms rank_val
#print axioms std2_test
#print axioms image
#print axioms run_iff
#print axioms search_iff

end Ytosk.Inverse.Interval

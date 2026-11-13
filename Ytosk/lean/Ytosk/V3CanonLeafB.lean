import Ytosk.V3DecPUntopA
import Mathlib.Data.List.Sort

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem canon_sib_le {N : Mat} (hSD : SibDec N) {p c d : Nat}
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

private theorem canon_child_bump {N : Mat} (hX : SInvX N) {p c : Nat}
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

private theorem canon_topped_children {N : Mat} (hX : SInvX N) {p : Nat}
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
    apply canon_child_bump hX hp2 hc
    rw [← hdb]
    exact canon_sib_le hX.loc.1 hc hd hcd

private theorem canon_tw_const (N : Mat) (pred : Nat × Nat × Nat → Bool) (β : Nat × Nat × Nat)
    (hp : pred β = true) : ∀ n i, i + n ≤ N.length →
    (∀ t, t < n → col N (i + t) = β) →
    (N.drop i).takeWhile pred = List.replicate n β ++ (N.drop (i + n)).takeWhile pred := by
  intro n
  induction n with
  | zero => intro i _ _; simp
  | succ n ih =>
    intro i hi hc
    have hc0 : col N i = β := by simpa using hc 0 (by omega)
    rw [List.drop_eq_getElem_cons (show i < N.length by omega), ← col_getElem' (show i < N.length by omega),
      List.takeWhile_cons, hc0]
    simp only [hp, ↓reduceIte, List.replicate_succ, List.cons_append]
    congr 1
    have he := ih (i + 1) (by omega) (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc (t + 1) (by omega))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

private theorem canon_leaf_interval {N : Mat} {p e : Nat} (he : EndAt N p e) (heN : e < N.length)
    (hl : ∀ c ∈ children N p, children N c = []) :
    ∀ t, t ∈ children N p ↔ p < t ∧ t ≤ e := by
  intro t
  constructor
  · intro ht
    refine ⟨(mem_children ht).1, ?_⟩
    by_contra hn
    have hpe := he.1
    exact he.2.2 (anc_between (anc0_of_child ht) (e + 1) (by omega) (by omega))
  · rintro ⟨hpt, hte⟩
    obtain ⟨c, hc, hct⟩ := child_toward (he.2.1 t (by omega) hte) (by omega) (by omega)
    have heq := anc0_leaf (hl c hc) hct
    exact heq ▸ hc

private theorem canon_bump_interval {N : Mat} (hX : SInvX N) {p : Nat}
    (hpN : p < N.length) (hp2 : entry N 2 p = 1)
    (hl : ∀ c ∈ children N p, col N c = bump N p → children N c = []) :
    ∃ k, (children N p).filter (fun c => decide (col N c = bump N p)) = List.range' (p + 1) k ∧
      p + 1 + k ≤ N.length ∧ ∀ t, t < k → col N (p + 1 + t) = bump N p := by
  let B := (children N p).filter (fun c => decide (col N c = bump N p))
  by_cases hn : B = []
  · exact ⟨0, hn, by omega, by simp⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_mem hn
  have hmch : m ∈ children N p := (List.mem_filter.mp hm).1
  have hmb : col N m = bump N p := by simpa using (List.mem_filter.mp hm).2
  have hpm := (mem_children hmch).1
  have hmN := (mem_children hmch).2
  have hbefore : ∀ c ∈ children N p, c ≤ m → col N c = bump N p := by
    intro c hc hcm
    apply canon_child_bump hX hp2 hc
    rw [← hmb]
    exact canon_sib_le hX.loc.1 hc hmch hcm
  have hall : ∀ t, p < t → t ≤ m → t ∈ B := by
    intro t hpt htm
    have hAt := anc_between (anc0_of_child hmch) t (by omega) htm
    obtain ⟨c, hc, hct⟩ := child_toward hAt (by omega) (by omega)
    have hcb := hbefore c hc (by have := hct.le; omega)
    have heq := anc0_leaf (hl c hc hcb) hct
    subst t
    exact List.mem_filter.mpr ⟨hc, by simpa using hcb⟩
  have hB : B = List.range' (p + 1) (m - p) := by
    apply List.Pairwise.eq_of_mem_iff ((children_sorted N p).filter _) List.pairwise_lt_range'
    intro t
    simp only [List.mem_range'_1]
    constructor
    · intro ht
      have hpt := (mem_children (List.mem_filter.mp ht).1).1
      have htm := hmax t ht
      omega
    · intro ht
      exact hall t (by omega) (by omega)
  refine ⟨m - p, hB, by omega, ?_⟩
  intro t ht
  have hmem := hall (p + 1 + t) (by omega) (by omega)
  simpa using (List.mem_filter.mp hmem).2

private theorem canon_sum_ones (n : Nat) : sumN (List.replicate n one) = natT n := by
  rw [sumN_replicate (show Single one from ⟨isOT_one, z, z, rfl⟩)]
  induction n with
  | zero => rfl
  | succ n ih =>
    change psi z z (mulT one n) = psi z z (natT n)
    rw [ih]

private theorem canon_leaf_exponent {N : Mat} {τ : Valn} (hG : Good3 N τ) {p : Nat}
    (hl : ∀ c ∈ children N p, col N c = bump N p → children N c = []) :
    sumN (one :: (children N p).map (bumpTerm N τ p)) =
      natT (((children N p).filter (fun c => decide (col N c = bump N p))).length + 1) := by
  have hm : (children N p).map (bumpTerm N τ p) =
      (children N p).map (fun c => if col N c = bump N p then one else z) := by
    apply List.map_congr_left
    intro c hc
    unfold bumpTerm
    by_cases hb : col N c = bump N p
    · rw [if_pos hb, hl c hc hb, List.map_nil, sumN_nil, omega_z, if_pos hb]
    · rw [if_neg hb, if_neg hb]
  have hot : ∀ t ∈ one :: (children N p).map (bumpTerm N τ p), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG p c
  rw [sumN_nzs hot, hm]
  have hn := nzs_map_ite (fun c => col N c = bump N p) (fun _ => one) (children N p)
    (fun _ _ _ => by simp [one])
  have hcons : nzs (one :: (children N p).map (fun c => if col N c = bump N p then one else z)) =
      one :: nzs ((children N p).map (fun c => if col N c = bump N p then one else z)) := by
    simp [nzs, one]
  rw [hcons, hn]
  simp only [List.map_const', ← List.replicate_succ]
  exact canon_sum_ones _

private theorem canon_nat_lt_omega {G : T} (hG : isOT G = true) (hn : G ≠ z) (n : Nat) :
    natT n < omega G := by
  have h1 : one ≤ G := one_le_of_ne_z hn
  have hw : omega one ≤ omega G := omega_le_omegaO isOT_one hG h1
  apply lt_of_lt_of_le (b := omega one) _ hw
  rw [omega_small one_lt_E0]
  simpa using app_natT_lt_add_w z n

private theorem canon_replicate_le (β : Nat × Nat × Nat) : ∀ m k (R : Mat),
    seqLtB (List.replicate m β) (List.replicate k β ++ R) = false → k ≤ m := by
  intro m
  induction m with
  | zero =>
    intro k R h
    cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ, seqLtB] at h
  | succ m ih =>
    intro k R h
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append] at h
      have := ih k R ((seqLtB_cons_false h).2 rfl)
      omega

private theorem canon_leaf_count_le {N : Mat} (hX : SInvX N) (hS1 : S1 N) {p a b : Nat}
    (ha : a ∈ children N p) (hb : b ∈ children N p) (hab : a < b)
    (hnext : ∀ e ∈ children N p, a < e → b ≤ e) (hcol : col N a = col N b)
    (hb2 : entry N 2 b = 1)
    (hall : ∀ c ∈ children N a, col N c = bump N a)
    (hla : ∀ c ∈ children N a, children N c = [])
    (hlb : ∀ c ∈ children N b, col N c = bump N b → children N c = []) :
    ((children N b).filter (fun c => decide (col N c = bump N b))).length ≤
      ((children N a).filter (fun c => decide (col N c = bump N a))).length := by
  have haN := (mem_children ha).2
  have hbN := (mem_children hb).2
  have hnb : ∀ c ∈ children N p, ¬ (a < c ∧ c < b) := by
    intro c hc hbet; have := hnext c hc hbet.1; omega
  have hend := endAt_sib ha hb hab hnb
  have hint := canon_leaf_interval hend (show b - 1 < N.length by omega) hla
  have hca : children N a = List.range' (a + 1) (b - a - 1) := by
    apply List.Pairwise.eq_of_mem_iff (children_sorted N a) List.pairwise_lt_range'
    intro t
    rw [hint t, List.mem_range'_1]
    omega
  have hba : bump N b = bump N a := by
    have h0 := congrArg Prod.fst hcol
    have h1 := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
    change entry N 0 a = entry N 0 b at h0
    change entry N 1 a = entry N 1 b at h1
    simp only [bump, h0, h1]
  let pred := fun c : Nat × Nat × Nat => decide (entry N 0 a < c.1)
  have hp : pred (bump N a) = true := by simp [pred, bump]
  have htw := canon_tw_const N pred (bump N a) hp (b - a - 1) (a + 1) (by omega)
    (fun t ht => hall _ ((hint _).mpr ⟨by omega, by omega⟩))
  have hsuba : subT N a = col N a :: List.replicate (b - a - 1) (bump N a) := by
    change col N a :: (N.drop (a + 1)).takeWhile pred = _
    rw [htw, show a + 1 + (b - a - 1) = b by omega,
      List.drop_eq_getElem_cons hbN, ← col_getElem' hbN, List.takeWhile_cons]
    have hf : pred (col N b) = false := by rw [← hcol]; simp [pred]; rfl
    simp [hf]
  obtain ⟨k, hcb, hkN, hcols⟩ := canon_bump_interval hX hbN hb2 hlb
  let predB := fun c : Nat × Nat × Nat => decide (entry N 0 b < c.1)
  have hpB : predB (bump N b) = true := by simp [predB, bump]
  have htwB := canon_tw_const N predB (bump N b) hpB k (b + 1) hkN hcols
  obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted N p) ha hb hab hnb
  have hseq := hS1 p A B a b hsplit
  rw [hsuba] at hseq
  change seqLtB (col N a :: _) (col N b :: (N.drop (b + 1)).takeWhile predB) = false at hseq
  rw [htwB, hba] at hseq
  have hkm := canon_replicate_le (bump N a) _ _ _ ((seqLtB_cons_false hseq).2 hcol)
  have hfa : (children N a).filter (fun c => decide (col N c = bump N a)) = children N a :=
    List.filter_eq_self.mpr (fun c hc => by simpa using hall c hc)
  rw [hfa, hca, hcb,
    List.length_range', List.length_range']
  exact hkm

/-- The hard canonical case where a bump child of b is not a leaf. -/
def CanonHard3 (N : Mat) (τ : Valn) : Prop :=
  ∀ p a b, a ∈ children N p → b ∈ children N p → a < b →
    (∀ e ∈ children N p, a < e → b ≤ e) →
    entry N 1 a = entry N 1 p + 1 → entry N 2 a = 1 → par N 1 a = some p →
    entry N 1 b = entry N 1 p + 1 → entry N 2 b = 1 → par N 1 b = some p →
    upg N (a - 1) = some a → topped N a = true →
    upg N (b - 1) ≠ some b → Counted N p b → children N a ≠ [] →
    (∃ j ∈ children N b, col N j = bump N b) →
    (∃ j ∈ children N b, col N j = bump N b ∧ children N j ≠ []) → τ.v b ≤ τ.v a

def HCanonHard3 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → CanonHard3 N σ

theorem canonHard2_of_3 {N : Mat} {τ : Valn} {rk : Bool → Nat → Nat} (hN : Std N) (hS : N ≠ SRO)
    (hC : Cons N τ) (hR : Rk N rk) (hG : Good3 N τ) (h : CanonHard3 N τ) : CanonHard2 N τ := by
  intro p a b ha hb hab hnext ha1 ha2 hpa hb1 hb2 hpb hup htop hno hcnt hca hbb
  by_cases hnon : ∃ j ∈ children N b, col N j = bump N b ∧ children N j ≠ []
  · exact h p a b ha hb hab hnext ha1 ha2 hpa hb1 hb2 hpb hup htop hno hcnt hca hbb hnon
  have hlb : ∀ j ∈ children N b, col N j = bump N b → children N j = [] := by
    intro j hj hjb
    by_contra hn
    exact hnon ⟨j, hj, hjb, hn⟩
  have hX := (sInvXJ_std hN hS).1
  have halla := canon_topped_children hX ha2 hca htop
  apply SibConsumer.canonical_v_le_of_exponents hC hG (mem_children ha).2 (mem_children hb).2
    (by omega) (by omega) (by omega) (by omega) hpa hpb
  rw [canon_leaf_exponent hG hlb]
  have hOT : ∀ t ∈ one :: (children N a).map (bumpTerm N τ a), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG a j
  by_cases hnonA : ∃ j ∈ children N a, children N j ≠ []
  · obtain ⟨j, hj, hnj⟩ := hnonA
    let G := sumN ((children N j).map τ.o)
    have hGot : isOT G = true := isOT_sumN _ (by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o d (mem_children hd).2)
    have hGne : G ≠ z := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnj
      exact foldl_sf_ne_z _ z (Or.inr ⟨τ.o d, List.mem_map.mpr ⟨d, hd, rfl⟩,
        single_ne_z (single_o hC hG (mem_children hd).2)⟩)
    have hbt : bumpTerm N τ a j = omega G := by unfold bumpTerm; rw [if_pos (halla j hj)]
    apply le_trans (le_of_lt (canon_nat_lt_omega hGot hGne _))
    rw [← hbt]
    exact T2SrcLeaf.mem_le_sumN hOT (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
  · have hla : ∀ j ∈ children N a, children N j = [] := by
      intro j hj; by_contra hn; exact hnonA ⟨j, hj, hn⟩
    rw [canon_leaf_exponent hG (fun j hj _ => hla j hj)]
    apply natT_le
    have hcol : col N a = col N b := by
      rw [entry_col N a, entry_col N b, hX.r0p a p (mem_children_iff.mp ha).2,
        hX.r0p b p (mem_children_iff.mp hb).2, ha1, hb1, ha2, hb2]
    have hlen := canon_leaf_count_le hX (S1_std hN) ha hb hab hnext hcol hb2 halla hla hlb
    omega

theorem hCanonHard2_of_3 (h : HCanonHard3) : HCanonHard2 := by
  intro N σ rk hN hS hC hR hG
  exact canonHard2_of_3 hN hS hC hR hG (h N σ rk hN hS hC hR hG)

#print axioms canonHard2_of_3
#print axioms hCanonHard2_of_3

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF17 : T2AtV3 (fun M ρ => SeedVFResV3R17 M ρ))
    (hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KAG2 M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF17 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R17`). -/
theorem translation_order_res23
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res22 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard2_of_3 hCanH3)
    hVF17
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res23 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res22 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hCanonHard2_of_3 hCanH3)
    hVF17
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res23
#print axioms translation_surj_res23

end Ytosk.V3Main.SeedPF

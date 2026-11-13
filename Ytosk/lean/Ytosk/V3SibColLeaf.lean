import Ytosk.V3SibMerge

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem sib_sib_le {N : Mat} (hSD : SibDec N) {p c d : Nat}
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

private theorem sib_child_bump {N : Mat} (hX : SInvX N) {p c : Nat}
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

private theorem sib_tw_const (N : Mat) (pred : Nat × Nat × Nat → Bool) (β : Nat × Nat × Nat)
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

private theorem sib_bump_interval {N : Mat} (hX : SInvX N) {p : Nat}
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
    apply sib_child_bump hX hp2 hc
    rw [← hmb]
    exact sib_sib_le hX.loc.1 hc hmch hcm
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

private theorem sib_sum_ones (n : Nat) : sumN (List.replicate n one) = natT n := by
  rw [sumN_replicate (show Single one from ⟨isOT_one, z, z, rfl⟩)]
  induction n with
  | zero => rfl
  | succ n ih =>
    change psi z z (mulT one n) = psi z z (natT n)
    rw [ih]

private theorem sib_leaf_exponent {N : Mat} {τ : Valn} (hG : Good3 N τ) {p : Nat}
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
  exact sib_sum_ones _

private theorem sib_nat_lt_omega {G : T} (hG : isOT G = true) (hn : G ≠ z) (n : Nat) :
    natT n < omega G := by
  have h1 : one ≤ G := one_le_of_ne_z hn
  have hw : omega one ≤ omega G := omega_le_omegaO isOT_one hG h1
  apply lt_of_lt_of_le (b := omega one) _ hw
  rw [omega_small one_lt_E0]
  simpa using app_natT_lt_add_w z n


private theorem sib_strip_replicate (β : Nat × Nat × Nat) : ∀ k (A B : Mat),
    seqLtB (List.replicate k β ++ A) (List.replicate k β ++ B) = false → seqLtB A B = false := by
  intro k
  induction k with
  | zero => intro A B h; exact h
  | succ k ih =>
    intro A B h
    rw [List.replicate_succ, List.cons_append, List.cons_append] at h
    exact ih A B ((seqLtB_cons_false h).2 rfl)

private theorem sib_bump_capacity {N : Mat} (hX : SInvX N) {a : Nat}
    (haN : a < N.length) (ha2 : entry N 2 a = 1)
    (hl : ∀ c ∈ children N a, col N c = bump N a → children N c = [])
    {m : Nat} {R : Mat}
    (hs : seqLtB (subT N a) (col N a :: (List.replicate m (bump N a) ++ R)) = false) :
    m ≤ ((children N a).filter (fun c => decide (col N c = bump N a))).length := by
  obtain ⟨k, hfilter, hkN, hcols⟩ := sib_bump_interval hX haN ha2 hl
  rw [hfilter, List.length_range']
  by_contra hmk
  have hkm : k < m := by omega
  let pred := fun c : Nat × Nat × Nat => decide (entry N 0 a < c.1)
  have hp : pred (bump N a) = true := by simp [pred, bump]
  have htw := sib_tw_const N pred (bump N a) hp k (a + 1) hkN hcols
  change seqLtB (col N a :: (N.drop (a + 1)).takeWhile pred) _ = false at hs
  have hs' := (seqLtB_cons_false hs).2 rfl
  rw [htw, show m = k + (m - k) by omega, List.replicate_add, List.append_assoc] at hs'
  have htail := sib_strip_replicate (bump N a) k _ _ hs'
  have hmpos : ∃ n, m - k = n + 1 := ⟨m - k - 1, by omega⟩
  obtain ⟨n, hn⟩ := hmpos
  rw [hn, List.replicate_succ, List.cons_append] at htail
  rcases tw_drop N (a + 1 + k) pred with hnil | ⟨htN, hpred, htw'⟩
  · rw [hnil] at htail
    simp [seqLtB] at htail
  · rw [htw'] at htail
    have hlt := (seqLtB_cons_false htail).1
    have hAt : Anc0 N a (a + 1 + k) := by
      have h0 : entry N 0 a < entry N 0 (a + 1 + k) := by simpa [pred] using hpred
      by_cases hk0 : k = 0
      · subst k
        simpa using anc0_of_par N 0 a (a + 1) (par0_next (by simpa using h0))
      · have hprev : a + k ∈ children N a := by
          have hmem : a + k ∈ List.range' (a + 1) k := by rw [List.mem_range'_1]; omega
          rw [← hfilter] at hmem
          exact (List.mem_filter.mp hmem).1
        have hAn := anc0_next (anc0_of_child hprev) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h0)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAn
    obtain ⟨c, hc, hct⟩ := child_toward hAt (by omega) htN
    have hceq : c = a + 1 + k := by
      have hle := hct.le
      by_contra hne
      have hcint : c ∈ List.range' (a + 1) k := by
        have := (mem_children hc).1
        rw [List.mem_range'_1]; omega
      rw [← hfilter] at hcint
      have hcb : col N c = bump N a := by simpa using (List.mem_filter.mp hcint).2
      have := anc0_leaf (hl c hc hcb) hct
      omega
    subst c
    have hneq : col N (a + 1 + k) ≠ bump N a := by
      intro heq
      have hmem : a + 1 + k ∈ (children N a).filter (fun c => decide (col N c = bump N a)) :=
        List.mem_filter.mpr ⟨hc, by simpa using heq⟩
      rw [hfilter, List.mem_range'_1] at hmem
      omega
    have hrev := colLtB_false hlt
    exact hneq (sib_child_bump hX ha2 hc hrev)


/-- The unresolved sibling comparison requires a nonleaf bump child on the right. -/
def SibColU3 (N : Mat) (τ : Valn) : Prop :=
  ∀ p u w, u ∈ children N p → w ∈ children N p → u < w → (∀ e ∈ children N p, u < e → w ≤ e) →
    col N u = col N w → col N u ≠ bump N p → ¬ (Counted N p u ∧ Counted N p w) →
    (∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []) → τ.v w ≤ τ.v u

def HSibColV3 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → SibColU3 N σ

theorem sibColU_of_3 {N : Mat} {τ : Valn} {rk : Bool → Nat → Nat} (hN : Std N) (hS : N ≠ SRO)
    (hC : Cons N τ) (hR : Rk N rk) (hG : Good3 N τ) (h : SibColU3 N τ) : SibColU N τ := by
  intro p u w hu hw huw hnext hcol hnotb hnotcnt
  by_cases hnon : ∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []
  · exact h p u w hu hw huw hnext hcol hnotb hnotcnt hnon
  have hlw : ∀ j ∈ children N w, col N j = bump N w → children N j = [] := by
    intro j hj hjb
    by_contra hn
    exact hnon ⟨j, hj, hjb, hn⟩
  have hX := (sInvXJ_std hN hS).1
  have huN := (mem_children hu).2
  have hwN := (mem_children hw).2
  have he1 : entry N 1 u = entry N 1 w := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
  have he2 : entry N 2 u = entry N 2 w := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcol
  by_cases hz1 : entry N 1 u = 0
  · rw [(hC w hwN).2, (hC u huN).2]
    unfold vRhs
    rw [if_pos hz1, if_pos (by omega)]
  have hz2 : entry N 2 u = 1 := by
    have hbound := hX.z2 u
    by_contra hn
    have hzero : entry N 2 u = 0 := by omega
    have hcnt0 : ∀ i, entry N 2 i = 0 → col N i ≠ bump N p → Counted N p i := by
      intro i hi hnb
      refine ⟨hnb, ?_⟩
      rintro ⟨hU, _⟩
      unfold isUpg at hU
      rw [List.any_eq_true] at hU
      obtain ⟨j, _, hu⟩ := hU
      have hu' : upg N j = some i := by simpa using hu
      have := upg_target_e2 hu'
      omega
    exact hnotcnt ⟨hcnt0 u hzero hnotb, hcnt0 w (by omega) (by rw [← hcol]; exact hnotb)⟩
  have hw2 : entry N 2 w = 1 := by omega
  have hparEq : par N 1 u = par N 1 w := by
    rw [par1_find, par1_find, ancL_eq (mem_children_iff.mp hu).2,
      ancL_eq (mem_children_iff.mp hw).2, he1]
  obtain ⟨m, hm⟩ := par1_exists hX.e00 hX.r01 (j := u) (by omega)
  have hmw : par N 1 w = some m := hparEq.symm.trans hm
  apply SibConsumer.canonical_v_le_of_exponents hC hG huN hwN hz1 (by omega) (by omega) (by omega) hm hmw
  rw [sib_leaf_exponent hG hlw]
  have hOT : ∀ t ∈ one :: (children N u).map (bumpTerm N τ u), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG u j
  by_cases hnonU : ∃ j ∈ children N u, col N j = bump N u ∧ children N j ≠ []
  · obtain ⟨j, hj, hjb, hnj⟩ := hnonU
    let G := sumN ((children N j).map τ.o)
    have hGot : isOT G = true := isOT_sumN _ (by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o d (mem_children hd).2)
    have hGne : G ≠ z := by
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hnj
      exact foldl_sf_ne_z _ z (Or.inr ⟨τ.o d, List.mem_map.mpr ⟨d, hd, rfl⟩,
        single_ne_z (single_o hC hG (mem_children hd).2)⟩)
    have hbt : bumpTerm N τ u j = omega G := by unfold bumpTerm; rw [if_pos hjb]
    apply le_trans (le_of_lt (sib_nat_lt_omega hGot hGne _))
    rw [← hbt]
    exact T2SrcLeaf.mem_le_sumN hOT (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
  · have hlu : ∀ j ∈ children N u, col N j = bump N u → children N j = [] := by
      intro j hj hjb; by_contra hn; exact hnonU ⟨j, hj, hjb, hn⟩
    rw [sib_leaf_exponent hG hlu]
    obtain ⟨k, hwfilter, hkN, hwcols⟩ := sib_bump_interval hX hwN hw2 hlw
    have hbump : bump N w = bump N u := by
      have h0 := congrArg Prod.fst hcol
      change entry N 0 u = entry N 0 w at h0
      simp only [bump, h0, he1]
    obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted N p) hu hw huw
      (fun e he hbet => by have := hnext e he hbet.1; omega)
    have hseq := S1_std hN p A B u w hsplit
    have htw := sib_tw_const N (fun c : Nat × Nat × Nat => decide (entry N 0 w < c.1))
      (bump N w) (by simp [bump]) k (w + 1) hkN hwcols
    unfold subT at hseq
    rw [htw, ← hcol, hbump] at hseq
    have hcap := sib_bump_capacity hX huN hz2 hlu hseq
    rw [hwfilter, List.length_range']
    apply natT_le
    omega

theorem hSibColV2_of_3 (h : HSibColV3) : HSibColV2 := by
  intro N σ rk hN hS hC hR hG
  exact sibColU_of_3 hN hS hC hR hG (h N σ rk hN hS hC hR hG)

#print axioms sibColU_of_3
#print axioms hSibColV2_of_3

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R21`). -/
theorem translation_order_res28
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res27 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hSibColV2_of_3 hSib3)
    hVF21
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res28 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res27 hDI hF hAbsU hSeeds hQR hQN hBXU2 (hSibColV2_of_3 hSib3)
    hVF21
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res28
#print axioms translation_surj_res28

end Ytosk.V3Main.SeedPF

import Ytosk.V3CanonLeafB

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

private theorem untop_sib_le {N : Mat} (hSD : SibDec N) {p c d : Nat}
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

private theorem untop_child_bump {N : Mat} (hX : SInvX N) {p c : Nat}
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

private theorem untop_topped_children {N : Mat} (hX : SInvX N) {p : Nat}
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
    apply untop_child_bump hX hp2 hc
    rw [← hdb]
    exact untop_sib_le hX.loc.1 hc hd hcd

private theorem untop_tw_const (N : Mat) (pred : Nat × Nat × Nat → Bool) (β : Nat × Nat × Nat)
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

private theorem untop_bump_interval {N : Mat} (hX : SInvX N) {p : Nat}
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
    apply untop_child_bump hX hp2 hc
    rw [← hmb]
    exact untop_sib_le hX.loc.1 hc hmch hcm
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

private theorem untop_sum_ones (n : Nat) : sumN (List.replicate n one) = natT n := by
  rw [sumN_replicate (show Single one from ⟨isOT_one, z, z, rfl⟩)]
  induction n with
  | zero => rfl
  | succ n ih =>
    change psi z z (mulT one n) = psi z z (natT n)
    rw [ih]

private theorem untop_leaf_exponent {N : Mat} {τ : Valn} (hG : Good3 N τ) {p : Nat}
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
  exact untop_sum_ones _

private theorem untop_nat_lt_omega {G : T} (hG : isOT G = true) (hn : G ≠ z) (n : Nat) :
    natT n < omega G := by
  have h1 : one ≤ G := one_le_of_ne_z hn
  have hw : omega one ≤ omega G := omega_le_omegaO isOT_one hG h1
  apply lt_of_lt_of_le (b := omega one) _ hw
  rw [omega_small one_lt_E0]
  simpa using app_natT_lt_add_w z n


private theorem untop_strip_replicate (β : Nat × Nat × Nat) : ∀ k (A B : Mat),
    seqLtB (List.replicate k β ++ A) (List.replicate k β ++ B) = false → seqLtB A B = false := by
  intro k
  induction k with
  | zero => intro A B h; exact h
  | succ k ih =>
    intro A B h
    rw [List.replicate_succ, List.cons_append, List.cons_append] at h
    exact ih A B ((seqLtB_cons_false h).2 rfl)

private theorem untop_bump_capacity {N : Mat} (hX : SInvX N) {a : Nat}
    (haN : a < N.length) (ha2 : entry N 2 a = 1)
    (hl : ∀ c ∈ children N a, col N c = bump N a → children N c = [])
    {m : Nat} {R : Mat}
    (hs : seqLtB (subT N a) (col N a :: (List.replicate m (bump N a) ++ R)) = false) :
    m ≤ ((children N a).filter (fun c => decide (col N c = bump N a))).length := by
  obtain ⟨k, hfilter, hkN, hcols⟩ := untop_bump_interval hX haN ha2 hl
  rw [hfilter, List.length_range']
  by_contra hmk
  have hkm : k < m := by omega
  let pred := fun c : Nat × Nat × Nat => decide (entry N 0 a < c.1)
  have hp : pred (bump N a) = true := by simp [pred, bump]
  have htw := untop_tw_const N pred (bump N a) hp k (a + 1) hkN hcols
  change seqLtB (col N a :: (N.drop (a + 1)).takeWhile pred) _ = false at hs
  have hs' := (seqLtB_cons_false hs).2 rfl
  rw [htw, show m = k + (m - k) by omega, List.replicate_add, List.append_assoc] at hs'
  have htail := untop_strip_replicate (bump N a) k _ _ hs'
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
    exact hneq (untop_child_bump hX ha2 hc hrev)

private theorem untop_nat_succ_lt : ∀ n, natT n < natT (n + 1)
  | 0 => T.z_lt_psi _ _ _
  | n + 1 => by
    change psi z z (natT n) < psi z z (natT (n + 1))
    rw [T.psi_lt_psi]
    exact Or.inr (Or.inr ⟨rfl, rfl, untop_nat_succ_lt n⟩)

/-- The remaining untopped case: a nonleaf early child of q, or an intervening sibling. -/
def DecPUntopR2 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    topped (M.take (r + L)) c0 = false →
    ((∃ d ∈ children M q, d < r + L ∧ children M d ≠ []) ∨ (∃ w ∈ children M r, c0 < w ∧ w < q)) →
    qnS M ρ r L q < τ.v c0

/-- Adjacent siblings with leaf early children of q satisfy the strict untopped bound. -/
theorem decPUntopR_of_R2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hun : upg M (r + L - 1) = none) (h : DecPUntopR2 M ρ r L q) : DecPUntopR M ρ r L q := by
  intro τ hτ Lc c0 hCL htop _hR
  by_cases hrest : (∃ d ∈ children M q, d < r + L ∧ children M d ≠ []) ∨
      (∃ w ∈ children M r, c0 < w ∧ w < q)
  · exact h τ hτ Lc c0 hCL htop hrest
  have hleafq : ∀ d ∈ children M q, d < r + L → children M d = [] := by
    intro d hd hdx
    by_contra hn
    exact hrest (Or.inl ⟨d, hd, hdx, hn⟩)
  have hnb : ∀ w ∈ children M r, ¬ (c0 < w ∧ w < q) := fun w hw hbet => hrest (Or.inr ⟨w, hw, hbet⟩)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hX := (sInvXJ_std hM hS).1
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hc0CL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hc0T := cl_mem_children hc0CL
  have hc0T' : c0 < (M.take (r + L)).length := (mem_children hc0T).2
  have hc0x : c0 < r + L := by rw [List.length_take] at hc0T'; omega
  have hc0M : c0 ∈ children M r := by
    rw [children_take] at hc0T; exact (List.mem_filter.mp hc0T).1
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0M).2
  have hcc0 : Counted (M.take (r + L)) r c0 := by
    have := (List.mem_filter.mp hc0CL).2; simpa using this
  have hc0q : c0 ≠ q := by rintro rfl; exact hnqT hcc0
  -- `q` is the largest child of `r`
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hxr : r + L ∉ children M r := fun h => by
    have := (mem_children_iff.mp h).2; rw [hq] at this; cases this; exact hqr rfl
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdl := (mem_children hd).2
    have hdx : d ≠ r + L := fun e => hxr (e ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2 := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0lq : c0 < q := lt_of_le_of_ne (hmax c0 hc0M) hc0q
  have hcol : col M q = col M c0 :=
    decPColEqU_holds hM hS I hlen hr hq hqr hncl Lc c0 hCL c0 q hc0M hqM le_rfl hc0lq le_rfl hnb
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have he2q : entry M 2 q = 1 := by have := I.be q (r + L) hxq hxb; omega
  have htopq : topped M q = true := by
    unfold topped
    rw [children_split_x hlen hxq, List.getLast?_append]
    simp [hxb]
  have hqcols := untop_topped_children hX he2q (List.ne_nil_of_mem hxq) htopq
  have hlastleaf : children M (r + L) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have := (mem_children hd).1
    have := (mem_children hd).2
    omega
  have hqleaves : ∀ d ∈ children M q, children M d = [] := by
    intro d hd
    have hdM := (mem_children hd).2
    by_cases hdlast : d = r + L
    · rw [hdlast]; exact hlastleaf
    · exact hleafq d hd (by omega)
  obtain ⟨n, hqfilter, hnM, hqrange⟩ := untop_bump_interval hX (show q < M.length by omega) he2q
    (fun d hd _ => hqleaves d hd)
  have hqall : (children M q).filter (fun d => decide (col M d = bump M q)) = children M q :=
    List.filter_eq_self.mpr (fun d hd => by simpa using hqcols d hd)
  have hchildrenq : children M q = List.range' (q + 1) n := by rwa [hqall] at hqfilter
  have hnlen : q + 1 + n = M.length := by
    have hmem := hxq
    rw [hchildrenq, List.mem_range'_1] at hmem
    omega
  let Q := (children M q).filter (fun d => decide (d < r + L))
  have hlenQ : Q.length + 1 = n := by
    have he := congrArg List.length (children_split_x hlen hxq)
    have hlenq : (children M q).length = n := by rw [hchildrenq, List.length_range']
    simp only [List.length_append, List.length_singleton] at he
    change (children M q).length = Q.length + 1 at he
    omega
  have hmapQ : Q.map (bumpTerm M ρ q) = List.replicate Q.length one := by
    calc
      _ = Q.map (fun _ => one) := by
        apply List.map_congr_left
        intro d hd
        obtain ⟨hdq, hdx⟩ := List.mem_filter.mp hd
        unfold bumpTerm
        rw [if_pos (hqcols d hdq), hqleaves d hdq, List.map_nil, sumN_nil, omega_z]
      _ = _ := by simp
  have hqn : qnS M ρ r L q = add (ρ.v r) (omega (natT n)) := by
    change add (ρ.v r) (omega (sumN (one :: Q.map (bumpTerm M ρ q)))) = _
    rw [hmapQ, ← List.replicate_succ, untop_sum_ones, hlenQ]
  have hsubq : subT M q = col M q :: List.replicate n (bump M q) := by
    unfold subT
    rw [untop_tw_const M _ (bump M q) (by simp [bump]) n (q + 1) hnM hqrange,
      hnlen, List.drop_length]
    simp
  have he2c : entry M 2 c0 = 1 := by
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcol
    change entry M 2 q = entry M 2 c0 at he
    omega
  have hbump : bump M q = bump M c0 := by
    have h0 := congrArg Prod.fst hcol
    have h1 := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
    change entry M 0 q = entry M 0 c0 at h0
    change entry M 1 q = entry M 1 c0 at h1
    simp only [bump, h0, h1]
  have hchildx : ∀ j ∈ children M c0, j < q := by
    intro j hj
    have hjM := (mem_children hj).2
    by_contra hn
    exact not_anc_sib hc0M hqM (by omega) (anc_between (anc0_of_child hj) q (by omega) (by omega))
  have hchildrenT : children (M.take (r + L)) c0 = children M c0 := by
    rw [children_take]
    exact List.filter_eq_self.mpr (fun j hj => by have := hchildx j hj; simpa using (show j < r + L by omega))
  have hchildrenj : ∀ j ∈ children M c0, children (M.take (r + L)) j = children M j := by
    intro j hj
    have hjq := hchildx j hj
    have hno : r + L ∉ children M j := by
      intro hxj
      have he := (mem_children_iff.mp hxj).2
      rw [hq] at he
      have := Option.some.inj he
      omega
    rw [children_take, children_filter_x hlen hno]
  have hfiltersame : (children (M.take (r + L)) c0).filter
      (fun j => decide (col (M.take (r + L)) j = bump (M.take (r + L)) c0)) =
      (children M c0).filter (fun j => decide (col M j = bump M c0)) := by
    rw [hchildrenT]
    apply List.filter_congr
    intro j hj
    have hjq := hchildx j hj
    rw [col_take M (by omega), bump_take M hc0x]
  let Y := sumN (one :: (children (M.take (r + L)) c0).map (bumpTerm (M.take (r + L)) τ c0))
  have hYlist : ∀ t ∈ one :: (children (M.take (r + L)) c0).map (bumpTerm (M.take (r + L)) τ c0),
      isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG c0 j
  have hYot : isOT Y = true := isOT_sumN _ hYlist
  have hExp : natT n < Y := by
    by_cases hnon : ∃ j ∈ children M c0, col M j = bump M c0 ∧ children M j ≠ []
    · obtain ⟨j, hj, hjb, hjnon⟩ := hnon
      have hjT : j ∈ children (M.take (r + L)) c0 := by rw [hchildrenT]; exact hj
      let G := sumN ((children (M.take (r + L)) j).map τ.o)
      have hGot : isOT G = true := isOT_sumN _ (by
        intro t ht; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
        exact hG.ot_o d (mem_children hd).2)
      have hGne : G ≠ z := by
        obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hjnon
        have hdT : d ∈ children (M.take (r + L)) j := by rw [hchildrenj j hj]; exact hd
        exact foldl_sf_ne_z _ z (Or.inr ⟨τ.o d, List.mem_map.mpr ⟨d, hdT, rfl⟩,
          single_ne_z (single_o hτ hG (mem_children hdT).2)⟩)
      have hbt : bumpTerm (M.take (r + L)) τ c0 j = omega G := by
        unfold bumpTerm
        rw [if_pos (by rw [col_take M (by have := hchildx j hj; omega), bump_take M hc0x]; exact hjb)]
      apply lt_of_lt_of_le (untop_nat_lt_omega hGot hGne n)
      rw [← hbt]
      exact T2SrcLeaf.mem_le_sumN hYlist (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hjT, rfl⟩))
    · have hleafc : ∀ j ∈ children M c0, col M j = bump M c0 → children M j = [] := by
        intro j hj hjb; by_contra hn; exact hnon ⟨j, hj, hjb, hn⟩
      have hleafT : ∀ j ∈ children (M.take (r + L)) c0,
          col (M.take (r + L)) j = bump (M.take (r + L)) c0 → children (M.take (r + L)) j = [] := by
        intro j hj hjb
        rw [hchildrenT] at hj
        have hjq := hchildx j hj
        rw [col_take M (by omega), bump_take M hc0x] at hjb
        rw [hchildrenj j hj, hleafc j hj hjb]
      change natT n < sumN (one :: (children (M.take (r + L)) c0).map (bumpTerm (M.take (r + L)) τ c0))
      rw [untop_leaf_exponent hG hleafT, hfiltersame]
      obtain ⟨l1, l2, hsplit⟩ := consec_split (children_sorted M r) hc0M hqM hc0lq hnb
      have hseq := S1_std hM r l1 l2 c0 q hsplit
      rw [hsubq, hcol, hbump] at hseq
      have hcap := untop_bump_capacity hX (show c0 < M.length by omega) he2c hleafc (R := [])
        (by simpa using hseq)
      exact lt_of_le_of_lt (natT_le hcap) (untop_nat_succ_lt _)
  have hvr : τ.v r = ρ.v r :=
    v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
  have he1q : entry M 1 r < entry M 1 q := by
    have hlt := par1_entry_lt (par1_x_r (show r + L < M.length by omega) I.z2 I.z1 hr)
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.1) hxb
    change entry M 1 (r + L) = entry M 1 q at he
    omega
  have he1c : entry M 1 r < entry M 1 c0 := by
    have he := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
    change entry M 1 q = entry M 1 c0 at he
    omega
  have hp1c : par M 1 c0 = some r := par1_of_child hpc0 he1c
  have hV : isOT (ρ.v r) = true := I.good.ot_v r (by omega)
  have hvc : τ.v c0 = add (ρ.v r) (omega Y) := by
    rw [(hτ c0 hc0T').2]
    unfold vRhs
    rw [entry_take M 1 hc0x, entry_take M 2 hc0x, if_neg (by omega), if_neg (by omega),
      par_take M 1 c0 hc0x, hp1c]
    change sf (add (τ.v r) (omega Y)) = add (ρ.v r) (omega Y)
    rw [hvr, sf_ot (isOT_add hV (isOT_omega hYot))]
  rw [hqn, hvc]
  exact add_lt_add_left _ (omega_lt_omega (isOT_natT n) hYot hExp)

#print axioms decPUntopR_of_R2

/-- Seed residuals with adjacent leaf-child cases removed from the untopped bound. -/
structure SeedPFResV3R16 (M : Mat) (ρ : Valn) : Prop where
  qr : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] → QRNoSwitchC M ρ r L Lc
  C1ut : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → DecPUntopR2 M ρ r L q
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r

theorem seedPFResV3R15_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedPFResV3R16 M ρ) : SeedPFResV3R15 M ρ :=
  ⟨h.qr, fun r L q hlen hr hq hqr hncl hun =>
    decPUntopR_of_R2 hM hS I Ctx hlen hr hq hqr hncl hun (h.C1ut r L q hlen hr hq hqr hncl hun),
    h.C2r⟩

/-- `SeedVFResV3R17` with `SeedPFResV3R16`. -/
structure SeedVFResV3R18 (M : Mat) (ρ : Valn) : Prop where
  pf : SeedPFResV3R16 M ρ
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem seedVFResV3R17_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk) (h : SeedVFResV3R18 M ρ) : SeedVFResV3R17 M ρ :=
  ⟨seedPFResV3R15_of hM hS I Ctx h.pf, h.qnDomF, h.C2r⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hCanH3 : HCanonHard3)
    (hVF18 : T2AtV3 (fun M ρ => SeedVFResV3R18 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3 hVF18 hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG

/-- **Order preservation of the translation below SRO** from the current residuals (`SeedVFResV3R18`). -/
theorem translation_order_res24
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res23 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R17_of C.std C.ne (coreW C.S C.I) C (hVF18 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hA hB hAS hBE hlt

/-- **Surjectivity of the translation below SRO** from the current residuals and `EvalFSNZ 2`. -/
theorem translation_surj_res24 (hFS : EvalFSNZ 2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res23 hDI hF hAbsU hSeeds hQR hQN hBXU2 hCanH3
    (fun M ρ rk C hz h2 => seedVFResV3R17_of C.std C.ne (coreW C.S C.I) C (hVF18 M ρ rk C hz h2))
    hK5 hC2R4 hFD hQNd hSC hCopy hVD hAG hFS hot hvN hlt

end

#print axioms translation_order_res24
#print axioms translation_surj_res24

end Ytosk.V3Main.SeedPF

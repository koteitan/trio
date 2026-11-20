import Ytosk.V3C2StepSide

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

/-- The replacement by Omega_s is allowed only in the low last summand. -/
def RightEnd (s sb y y' : T) : Prop :=
  ∃ P t t', y = app P t ∧ y' = app P t' ∧ Single t ∧ Single t' ∧ t' < t ∧
    ((∃ w x x', t = psi w x z ∧ t' = psi w x' z) ∨
      (t' = psi s z z ∧ t < psi (succ sb) z z))

def AccLeP (acc y y' : T) : Prop :=
  ∀ P t t', y = app P t → y' = app P t' → Single t → Single t' →
    lt acc y = true → acc ≤ P

theorem right_acc_iff {s sb y y' acc : T} (h : RightEnd s sb y y') (hA : AccLeP acc y y') :
    (lt acc y = true ↔ lt acc y' = true) := by
  obtain ⟨P, t, t', hy, hy', ht, ht', hlt, _⟩ := h
  have hylt : y' < y := by rw [hy, hy']; exact app_lt_app_left P hlt
  constructor
  · intro hac
    have hle := hA P t t' hy hy' ht ht' hac
    have htne : t' ≠ z := by obtain ⟨_, w, x, he⟩ := ht'; rw [he]; simp
    exact lt_of_le_of_lt hle (by rw [hy']; exact lt_app_of htne)
  · intro hac; exact lt_trans hac hylt

theorem single_threshold_same {sb w x x' : T} :
    (psi w x z < psi (succ sb) z z ↔ psi w x' z < psi (succ sb) z z) := by
  simp [psi_lt_psi]

theorem right_split {s sb y y' : T} (hs : s ≤ sb) (h : RightEnd s sb y y') :
    ((split y (psi (succ sb) z z)).2 = z ∧ (split y' (psi (succ sb) z z)).2 = z) ∨
    ((split y (psi (succ sb) z z)).2 ≠ z ∧ (split y' (psi (succ sb) z z)).2 ≠ z ∧
      (split y (psi (succ sb) z z)).1 = (split y' (psi (succ sb) z z)).1) := by
  obtain ⟨P, t, t', rfl, rfl, ht, ht', _, hshape⟩ := h
  obtain ⟨_, w, x, rfl⟩ := ht
  obtain ⟨_, w', x', rfl⟩ := ht'
  have hlow : (psi w x z < psi (succ sb) z z ↔ psi w' x' z < psi (succ sb) z z) := by
    rcases hshape with ⟨v, b, b', he, he'⟩ | ⟨he, hlo⟩
    · have hw := congrArg (fun t => match t with | z => z | psi a _ _ => a) he
      have hw' := congrArg (fun t => match t with | z => z | psi a _ _ => a) he'
      simp only at hw hw'
      subst w; subst w'
      exact single_threshold_same
    · have hw := congrArg (fun t => match t with | z => z | psi a _ _ => a) he
      simp only at hw
      have hsb : psi s z z < psi (succ sb) z z := (lt_theta_iff).mpr hs
      have hlo' : psi w' x' z < psi (succ sb) z z := by
        rw [he]
        exact hsb
      exact iff_of_true hlo hlo'
  rw [split_app_single P, split_app_single P]
  by_cases hp : (split P (psi (succ sb) z z)).2 = z
  · by_cases ht : psi w x z < psi (succ sb) z z
    · have ht' := hlow.mp ht
      rw [if_neg (by exact fun hh => hh.2 ht), if_neg (by exact fun hh => hh.2 ht')]
      exact Or.inr ⟨by simp [app_ne_z_right], by simp [app_ne_z_right], rfl⟩
    · have ht' : ¬ psi w' x' z < psi (succ sb) z z := fun hh => ht (hlow.mpr hh)
      rw [if_pos ⟨hp, ht⟩, if_pos ⟨hp, ht'⟩]
      exact Or.inl ⟨rfl, rfl⟩
  · rw [if_neg (fun hh => hp hh.1), if_neg (fun hh => hp hh.1)]
    exact Or.inr ⟨app_ne_z_left hp, app_ne_z_left hp, rfl⟩

/-- A high cut cannot be a top-level replacement by low Omega_s. -/
theorem cutA_inner_of_high {s a0 sb y y' : T} (hs : s ≤ sb)
    (hc : CutA s a0 y y') (hhi : (split y' (psi (succ sb) z z)).2 = z) : CutAN s a0 y y' := by
  induction hc with
  | here =>
    have hlt : psi s z z < psi (succ sb) z z := (lt_theta_iff).mpr hs
    change lt (psi s z z) (psi (succ sb) z z) = true at hlt
    simp only [split, if_pos hlt] at hhi
    cases hhi
  | sub h => exact CutAN.sub h
  | arg _ h => exact CutAN.arg h
  | rest _ h ih =>
    apply CutAN.rest (ih ?_)
    simp only [split] at hhi
    split at hhi
    · simp at hhi
    · exact hhi

theorem stepCore_of_right {s a0 va acc sb y y' : T} (hs : s ≤ sb)
    (hR : RightEnd s sb y y') (hA : AccLeP acc y y') (hc : CutA s a0 y y') :
    StepCore s a0 va acc sb y y' := by
  refine ⟨right_acc_iff hR hA, fun _ => ?_⟩
  rcases right_split hs hR with ⟨hl, hl'⟩ | ⟨hl, hl', hh⟩
  · exact Or.inl ⟨hl, hl', hc⟩
  · exact Or.inr ⟨hl, hl', hh⟩

theorem rootStepCore_of_right {s a0 va acc sb y y' : T} (hs : s ≤ sb)
    (hR : RightEnd s sb y y') (hA : AccLeP acc y y') (hc : CutA s a0 y y') :
    RootStepCore s a0 va acc sb y y' := by
  refine ⟨right_acc_iff hR hA, fun _ => ?_⟩
  rcases right_split hs hR with ⟨hl, hl'⟩ | ⟨hl, hl', hh⟩
  · exact Or.inl ⟨hl, hl', cutA_inner_of_high hs hc hl'⟩
  · exact Or.inr ⟨hl, hl', hh⟩

theorem cutA_strict {s a0 y y' : T} (hsa : s < a0) (hc : CutA s a0 y y') : y' < y := by
  induction hc with
  | here => exact psi_lt_psi.mpr (Or.inl hsa)
  | sub _ ih => exact psi_lt_psi.mpr (Or.inl ih)
  | arg _ _ ih => exact psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, ih⟩))
  | rest _ _ ih => exact psi_lt_psi.mpr (Or.inr (Or.inr ⟨rfl, rfl, ih⟩))

theorem cutA_same_index_arg {s a0 sb y y' : T} (hsa : s < a0)
    (hc : CutA s a0 (psi sb y z) (psi sb y' z)) : CutA s a0 y y' := by
  cases hc with
  | here => exact False.elim (lt_irrefl _ hsa)
  | sub h => exact False.elim (lt_irrefl _ (cutA_strict hsa h))
  | arg _ h => exact h
  | rest _ h => cases h

theorem cutAN_same_index_arg {s a0 sb y y' : T} (hsa : s < a0)
    (hc : CutAN s a0 (psi sb y z) (psi sb y' z)) : CutA s a0 y y' := by
  cases hc with
  | sub h => exact False.elim (lt_irrefl _ (cutA_strict hsa h))
  | arg h => exact h
  | rest h => cases h

structure CountSideR6 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  right : b ≠ k → CL M b ≠ [] →
    RightEnd s (ρ.v b) (argT M ρ b) (argT N σ b) ∧
    AccLeP (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (argT M ρ b) (argT N σ b)

inductive ChainPathS6 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS6 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR6 M N ρ σ s a0 k a b e →
      ChainPathS6 M N ρ σ s a0 k b → ChainPathS6 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR2 M N ρ σ s a c e →
      ChainPathS6 M N ρ σ s a0 k c → ChainPathS6 M N ρ σ s a0 k a

theorem ChainPathS6.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS6 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS6.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS6 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR6 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      (CL M c0 ≠ [] → RightEnd (qnS M ρ r L q) (ρ.v c0) (argT M ρ c0) (argT (G2 M r L n) σ c0) ∧
        AccLeP (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT M ρ c0) (argT (G2 M r L n) σ c0))

theorem v_same_on_right_path {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0]) (hca : Anc0 M c0 a)
    (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
    (hnil : CL M a ≠ []) : ρ.v a = σ.v a := by
  have I := coreW C.S C.I
  cases hp with
  | base =>
    have hu := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
    have hqx := par_lt M 0 _ _ hq
    have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
    have hrq := par_lt M 0 _ _ hpq
    have hy : argT M ρ (q - 1) = z := argT_upg_next I.r0p (by simpa [Nat.sub_add_cancel (show 1 ≤ q by omega)] using hu)
    have hnz := (argT_ne_zero_iff I.cons I.good (a := q - 1) (by omega)).2 hnil
    exact False.elim (hnz hy)
  | counted e _ tail => exact count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hca tail.anc e
  | bump e _ _ => exact False.elim (hnil (bump_start_cl_nil e I.r0p I.z2 I.sd I.z1 I.be))


/-- Restore the cores and compute cuts together, so the child cut is available at each edge. -/
theorem ChainPathS6.restore_cut {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    (hXN : SInvX (G2 M r L n)) {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    {a : Nat} (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
    (ha : Anc0 M c0 a) (hnb : ∀ p, par M 0 a = some p → col M a ≠ Ytosk.bump M p)
    (hrka : rk true a < rk true r)
    (hbase : CutA (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1))) :
    ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a ∧
    CutA (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a) ∧
    (a ≠ q - 1 → CutAN (qnS M ρ r L q) (ρ.v q) (ρ.o a) (σ.o a)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJ⟩ := sInvXJ_std C.std C.ne
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have hs0 : qnS M ρ r L q ≤ ρ.v c0 := le_trans hsa.le (c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL)
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  induction hp with
  | base => exact ⟨.base, hbase, fun hn => False.elim (hn rfl)⟩
  | @counted a b e hside htail ih =>
    have hbCL : b ∈ CL M a := by rw [e.clM]; simp
    have hb := cl_mem_children hbCL
    have hbM := (mem_children hb).2
    have hbCLN : b ∈ CL (G2 M r L n) a := by rw [e.clN]; simp
    have hbN := (mem_children (cl_mem_children hbCLN)).2
    have haM : a < M.length := by have := (mem_children hb).1; omega
    have hab := anc0_of_child hb
    have hcb := ha.trans hab
    have hbcnt : Counted M a b := by simpa using (List.mem_filter.mp hbCL).2
    have hbnb : ∀ p, par M 0 b = some p → col M b ≠ Ytosk.bump M p := by
      intro p hp
      have heq : p = a := Option.some.inj (hp.symm.trans (mem_children_iff.mp hb).2)
      subst p
      exact hbcnt.1
    have hrkb := (I.rank a haM).2.1 b hb hbcnt.1 hbcnt.2
    obtain ⟨htail5, hcutB, _⟩ := ih hcb hbnb (by omega)
    have hcore : b ≠ q - 1 → CL M b ≠ [] →
        StepCore (qnS M ρ r L q) (ρ.v q) (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
          (ρ.v b) (argT M ρ b) (argT (G2 M r L n) σ b) := by
      intro hbk hnil
      have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
      have harg : CutA (qnS M ρ r L q) (ρ.v q) (argT M ρ b) (argT (G2 M r L n) σ b) := by
        have hc := hcutB
        have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq I.cons I.good hbM
        have hoN : σ.o b = psi (ρ.v b) (argT (G2 M r L n) σ b) z := by
          rw [hv]
          exact o_cl_eq hCN hGN hbN
        rw [hoM, hoN] at hc
        exact cutA_same_index_arg hsa hc
      have hsb := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL hcb htail.anc hbk hbnb
      obtain ⟨hR, hA⟩ := hside.right hbk hnil
      exact stepCore_of_right (le_trans hs0 hsb) hR hA harg
    obtain ⟨hclB, hnz⟩ := path_arguments_same_zero C hz h2 hlen hr hq hqr hn hCN hGN hCL hcb htail.anc
    have hstep : StepSide (qnS M ρ r L q) (ρ.v q) (ρ.v a)
        (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (ρ.v b) (argT M ρ b)
        (σ.v b) (argT (G2 M r L n) σ b) := by
      by_cases hbk : b = q - 1
      · have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
        have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
        have hu : upg M b = some (b + 1) := by rw [hbk, Nat.sub_add_cancel (show 1 ≤ q by omega)]; exact hup
        exact stepSide_endpoint I.r0p hu hclB _ _ _ _
      · by_cases hnil : CL M b = []
        · have hy : argT M ρ b = z := by simp [argT, hnil, sumN, spArg]
          have hy' : argT (G2 M r L n) σ b = z := by simp [argT, hclB, hnil, sumN, spArg]
          rw [hy, hy']
          exact stepSide_zero _ _ _ _ _ _
        · have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail hnil
          exact stepSide_of_core hv hnz (hcore hbk hnil)
    have hane : a ≠ q - 1 := by have := htail.anc.le; have := (mem_children hb).1; omega
    have hlevel := path_v_ge_c0 C.std C.ne I hlen hr hq hqr hncl hCL ha (hab.trans htail.anc) hane hnb
    have hfull : CountSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) a b e :=
      ⟨count_v_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha htail.anc e,
       le_trans hs0 hlevel, count_earlier C hz h2 hlen hr hq hqr hn hCN hGN hCL ha htail.anc e hrka, hstep⟩
    have hc := counted_link_cut I.cons I.good hCN hGN hsa.le e hfull hcutB
    exact ⟨.counted e ⟨hcore⟩ htail5, hc.1, fun _ => hc.2⟩
  | @bump a c e hside htail ih =>
    have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
    have haM : a < M.length := by have := (mem_children e.childM).1; have := (mem_children e.childM).2; omega
    have hc2 : entry M 2 c = 0 := by
      by_contra hn
      have hc1 := hJ c e.j hn (mem_children_iff.mp e.kidM).2
      have hj1 := e1_of_col e.bumpM
      exact hn (hXM.loc.2.2.2 a e.j c e.childM e.bumpM e.kidM (by omega)).1
    have hcnb : ∀ p, par M 0 c = some p → col M c ≠ Ytosk.bump M p := by
      intro p _ hb
      have := e2_of_col hb
      omega
    have ha2 : entry M 2 a ≠ 0 := by have := I.be a e.j e.childM e.bumpM; omega
    have ha1 : entry M 1 a ≠ 0 := by intro h0; exact ha2 (I.r12 a h0)
    have hrkc := ((I.rank a haM).2.2 ha1).2.2 ha2 e.j e.childM e.bumpM c e.kidM
    have hrkva := (I.rank a haM).1
    obtain ⟨htail5, hcutC, _⟩ := ih (ha.trans hac) hcnb (by omega)
    have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
    have hra : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := ha.le; omega
    have hrest := bumpSide_of_retained C hz h2 hlen hr hq hqr hn hCN hGN e hra htail.anc hrka hside
    have hfull : BumpSide M (G2 M r L n) ρ σ (qnS M ρ r L q) a c e :=
      ⟨chain_base_same C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL ha (hac.trans htail.anc),
       hrest.grandSum, hrest.grandOmega, hrest.bumpSum, hrest.bumpOmega, hrest.parentAdd⟩
    have hc := bump_link_cut hXM hXN I.cons I.good hCN hGN hs hsa.le e hfull hcutC
    exact ⟨.bump e hside htail5, hc.1, fun _ => hc.2⟩

/-- The C2 base cut and structural facts initialize the simultaneous restoration. -/
theorem restore_cut_C2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
    CutA (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0) ∧
    (c0 ≠ q - 1 → CutAN (qnS M ρ r L q) (ρ.v q) (ρ.o c0) (σ.o c0)) := by
  have I := coreW C.S C.I
  obtain ⟨hXM, hJM⟩ := sInvXJ_std C.std C.ne
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  obtain ⟨hpq, _, _⟩ := c_q_facts C.std C.ne I hlen hr hq hqr hncl
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hL2 : 2 ≤ L := by omega
  have hx : M.length - 1 = r + L := by omega
  have hxM : r + L < M.length := by omega
  have h2x : 0 < entry M 2 (r + L) := by
    obtain ⟨_, _, _, he, _, _⟩ := (par2_iff M hxM).mp hr
    have he' : entry M 2 r < entry M 2 (r + L) := he
    omega
  have hz : col M (M.length - 1) ≠ (0, 0, 0) := by
    intro he
    have h := e2_of_col he
    rw [hx] at h
    omega
  have h2 : TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow
    rw [hx]
    simp only [show 0 < TRIO.entry M 2 (r + L) from h2x, if_true]
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hqm : q - 1 + 1 = q := by omega
  have hbaseM : upg M (q - 1) = some (q - 1 + 1) := by
    rw [hqm]
    exact ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  have hbaseN : upg (G2 M r L n) (q - 1) = some (q - 1 + 1) := by
    rw [← upg_take (G2 M r L n) (show q - 1 + 1 < r + L by omega),
      gexp_take_x hlen (show 1 ≤ n by omega), upg_take M (show q - 1 + 1 < r + L by omega)]
    exact hbaseM
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hbase : CutA (qnS M ρ r L q) (ρ.v q) (ρ.o (q - 1)) (σ.o (q - 1)) := by
    have h := chain_base I.r0p I.z2 I.cons I.good hXN.r0p hXN.z2 hCN hGN
      (c := q - 1) (by omega) (by omega) hbaseM hbaseN (s := qnS M ρ r L q) (by rwa [hqm])
    simpa only [hqm] using h
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) (qnS_gt M ρ r L q)
  have hsa : qnS M ρ r L q ≤ ρ.v q := le_of_lt (qn_vqlt C.std C.ne I hlen hr hq hqr)
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hc := cl_mem_children hcCL
  have hcCnt : Counted M r c0 := by simpa using (List.mem_filter.mp hcCL).2
  have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
  have hrkc := (I.rank r hrM).2.1 c0 hc hcCnt.1 hcCnt.2
  have hcnb : ∀ p, par M 0 c0 = some p → col M c0 ≠ Ytosk.bump M p := by
    intro p hp
    have heq : p = r := Option.some.inj (hp.symm.trans (mem_children_iff.mp hc).2)
    subst p
    exact hcCnt.1
  exact hp.restore_cut C hSib3 hz h2 hlen hr hq hqr hncl hn hCN hGN hXN hCL (Anc0.refl _) hcnb hrkc hbase

theorem chainPathS5_of_S6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS6 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 :=
  (restore_cut_C2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hp).1

theorem hC2PathR5_of_R6 (hSib3 : HSibColV3)
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR6 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR5 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hright⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨hp5, _, hcutN⟩ := restore_cut_C2 C hSib3 hlen hr hq hqr hncl hn hCN hGN hCL hp
  refine ⟨pre, c0, hCL, hne, hp5, ?_⟩
  intro hnil
  have I := coreW C.S C.I
  have hv := v_same_on_right_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL (Anc0.refl _) hp hnil
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hcM := (mem_children (cl_mem_children hcCL)).2
  have hqx := par_lt M 0 _ _ hq
  have hcN : c0 < (G2 M r L n).length := by
    have hl : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hprod := Nat.mul_le_mul_right L hn
    have := hp.anc.le
    omega
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have harg : CutA (qnS M ρ r L q) (ρ.v q) (argT M ρ c0) (argT (G2 M r L n) σ c0) := by
    have hc := hcutN hne
    have hoM : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq I.cons I.good hcM
    have hoN : σ.o c0 = psi (ρ.v c0) (argT (G2 M r L n) σ c0) z := by
      rw [hv]
      exact o_cl_eq hCN hGN hcN
    rw [hoM, hoN] at hc
    exact cutAN_same_index_arg hsa hc
  have hXM := (sInvXJ_std C.std C.ne).1
  have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
    (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
  have hs0 := le_trans hsa.le (c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL)
  obtain ⟨hR, hA⟩ := hright hnil
  exact rootStepCore_of_right hs0 hR hA harg

end Ytosk.AC2

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR6 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR6 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR6 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res57
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res56 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR5_of_R6 hSib3 hC2PathR6) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res67
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res66 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR5_of_R6 hSib3 hC2PathR6) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF







#print axioms Ytosk.AC2.right_acc_iff
#print axioms Ytosk.AC2.single_threshold_same
#print axioms Ytosk.AC2.right_split
#print axioms Ytosk.AC2.cutA_inner_of_high
#print axioms Ytosk.AC2.stepCore_of_right
#print axioms Ytosk.AC2.rootStepCore_of_right
#print axioms Ytosk.AC2.cutA_strict
#print axioms Ytosk.AC2.cutA_same_index_arg
#print axioms Ytosk.AC2.cutAN_same_index_arg
#print axioms Ytosk.AC2.v_same_on_right_path
#print axioms Ytosk.AC2.ChainPathS6.restore_cut
#print axioms Ytosk.AC2.restore_cut_C2
#print axioms Ytosk.AC2.chainPathS5_of_S6
#print axioms Ytosk.AC2.hC2PathR5_of_R6
#print axioms Ytosk.V3Main.SeedPF.translation_order_res57
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res67

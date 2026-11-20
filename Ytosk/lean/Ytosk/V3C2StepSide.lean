import Ytosk.V3C2BumpList

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

/-- Only the accumulator comparison and the triggered split data remain. -/
def StepCore (s a0 va acc sb yb yb' : T) : Prop :=
  (lt acc yb = true ↔ lt acc yb' = true) ∧
  (Trigger va acc sb yb →
    (((split yb (psi (succ sb) z z)).2 = z ∧ (split yb' (psi (succ sb) z z)).2 = z ∧ CutA s a0 yb yb') ∨
     ((split yb (psi (succ sb) z z)).2 ≠ z ∧ (split yb' (psi (succ sb) z z)).2 ≠ z ∧
       (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb) z z)).1)))

/-- The root needs an inner argument cut in the zero-low branch. -/
def RootStepCore (s a0 va acc sb yb yb' : T) : Prop :=
  (lt acc yb = true ↔ lt acc yb' = true) ∧
  (Trigger va acc sb yb →
    (((split yb (psi (succ sb) z z)).2 = z ∧ (split yb' (psi (succ sb) z z)).2 = z ∧ CutAN s a0 yb yb') ∨
     ((split yb (psi (succ sb) z z)).2 ≠ z ∧ (split yb' (psi (succ sb) z z)).2 ≠ z ∧
       (split yb (psi (succ sb) z z)).1 = (split yb' (psi (succ sb) z z)).1)))

/-- `k` is the endpoint, instantiated as q-1 at a C2 frame. -/
structure CountSideR5 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  core : b ≠ k → CL M b ≠ [] → StepCore s a0 (ρ.v a) (spArg (ρ.v a) z (sumN (e.preM.map ρ.o)))
    (ρ.v b) (argT M ρ b) (argT N σ b)

inductive ChainPathS5 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathS5 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR5 M N ρ σ s a0 k a b e →
      ChainPathS5 M N ρ σ s a0 k b → ChainPathS5 M N ρ σ s a0 k a
  | bump {a c} (e : BumpLink M N a c) : BumpSideR2 M N ρ σ s a c e →
      ChainPathS5 M N ρ σ s a0 k c → ChainPathS5 M N ρ σ s a0 k a

theorem ChainPathS5.toPath {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS5 M N ρ σ s a0 k a) : ChainPath M N k a := by
  induction hp with
  | base => exact .base
  | counted e _ _ ih => exact .counted e ih
  | bump e _ _ ih => exact .bump e ih

theorem ChainPathS5.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathS5 M N ρ σ s a0 k a) : Anc0 M a k := hp.toPath.anc

def C2ChainPathR5 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∧
      (CL M c0 ≠ [] → RootStepCore (qnS M ρ r L q) (ρ.v q) (ρ.v r)
        (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v c0) (argT M ρ c0) (argT (G2 M r L n) σ c0))

/-- With fixed subscripts, the second trigger condition reads only argument nonzeroness. -/
theorem trigger_second_iff {va sb y y' : T} (hy : y ≠ z ↔ y' ≠ z) :
    (lt (psi va z z) (psi sb y z) = true ↔ lt (psi va z z) (psi sb y' z) = true) := by
  change psi va z z < psi sb y z ↔ psi va z z < psi sb y' z
  have hz : (z < y ↔ z < y') := by
    have hzy : z < y ↔ y ≠ z := by cases y <;> simp
    have hzy' : z < y' ↔ y' ≠ z := by cases y' <;> simp
    rwa [hzy, hzy']
  simp only [psi_lt_psi, not_lt_z, and_false, or_false]
  rw [hz]

theorem stepSide_zero (s a0 va acc sb sb' : T) : StepSide s a0 va acc sb z sb' z := by
  constructor
  · simp [Trigger, lt]
  · intro ht; exact False.elim (T.not_lt_z acc ht.1)

theorem rootStepSide_zero (s a0 va acc sb sb' : T) : RootStepSide s a0 va acc sb z sb' z := by
  constructor
  · simp [Trigger, lt]
  · intro ht; exact False.elim (T.not_lt_z acc ht.1)

theorem stepSide_of_core {s a0 va acc sb y sb' y' : T}
    (hv : sb = sb') (hy : y ≠ z ↔ y' ≠ z) (h : StepCore s a0 va acc sb y y') :
    StepSide s a0 va acc sb y sb' y' := by
  subst sb'
  exact ⟨and_congr h.1 (trigger_second_iff hy), h.2⟩

theorem rootStepSide_of_core {s a0 va acc sb y sb' y' : T}
    (hv : sb = sb') (hy : y ≠ z ↔ y' ≠ z) (h : RootStepCore s a0 va acc sb y y') :
    RootStepSide s a0 va acc sb y sb' y' := by
  subst sb'
  exact ⟨and_congr h.1 (trigger_second_iff hy), h.2⟩

/-- An argument is nonzero exactly when its column has a counted child. -/
theorem argT_ne_zero_iff {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {a : Nat}
    (ha : a < M.length) : argT M ρ a ≠ z ↔ CL M a ≠ [] := by
  constructor
  · intro h he
    apply h
    simp [argT, he, sumN, spArg]
  · intro h
    obtain ⟨hs, hp⟩ := cl_vals hC hG ha
    apply spArg_ne_z (ρ.v a) _ z (Or.inr ?_)
    exact Ytosk.sumN_ne_z hs hp (by simpa using h)

/-- A next-column upgrader has no argument. -/
theorem argT_upg_next {M : Mat} {ρ : Valn} (hR0 : R0P M) {a : Nat}
    (hu : upg M a = some (a + 1)) : argT M ρ a = z := by
  have hleaf : children M a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have he := leaf_of_upg_next hR0 hu d (anc0_of_child hd)
    have := (mem_children hd).1
    omega
  simp [argT, CL, hleaf, sumN, spArg]

/-- A bump jump starts at a topped column, whose counted-child list is empty. -/
theorem bump_start_cl_nil {M N : Mat} {a c : Nat} (e : BumpLink M N a c)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hBE : BumpE2 M) : CL M a = [] := by
  obtain ⟨l, hl⟩ := ACpF.c1_last_list (children_sorted M a) e.childM e.lastM
  have htop : topped M a = true := by
    unfold topped
    have hlast : (children M a).getLast? = some e.j := by rw [hl, List.getLast?_append]; simp
    rw [hlast]
    simpa using e.bumpM
  exact AQS.cl_nil_of_topped hR0 hZ2 hSD hZ1 hBE htop

theorem rootStepSide_of_nil {M N : Mat} {ρ σ : Valn} {a : Nat}
    (hM : CL M a = []) (hN : CL N a = []) (s a0 va acc : T) :
    RootStepSide s a0 va acc (ρ.v a) (argT M ρ a) (σ.v a) (argT N σ a) := by
  have hy : argT M ρ a = z := by simp [argT, hM, sumN, spArg]
  have hy' : argT N σ a = z := by simp [argT, hN, sumN, spArg]
  rw [hy, hy']
  exact rootStepSide_zero _ _ _ _ _ _

theorem stepSide_endpoint {M N : Mat} {ρ σ : Valn} {a : Nat} (hR0 : R0P M)
    (hu : upg M a = some (a + 1)) (hCL : CL N a = CL M a) (s a0 va acc : T) :
    StepSide s a0 va acc (ρ.v a) (argT M ρ a) (σ.v a) (argT N σ a) := by
  have hleaf : children M a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have := leaf_of_upg_next hR0 hu d (anc0_of_child hd)
    have := (mem_children hd).1
    omega
  have hy : argT M ρ a = z := argT_upg_next hR0 hu
  have hy' : argT N σ a = z := by
    unfold argT
    rw [hCL]
    simp [CL, hleaf, sumN, spArg]
  rw [hy, hy']
  exact stepSide_zero _ _ _ _ _ _

/-- The endpoint and every bump source have no counted children. -/
theorem v_same_of_path_nonempty {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0]) (hca : Anc0 M c0 a)
    (hp : ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a)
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

/-- On the path, equal counted-child lists give equal argument nonzeroness. -/
theorem path_arguments_same_zero {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 a : Nat} (hCL : CL M r = pre ++ [c0])
    (hca : Anc0 M c0 a) (hak : Anc0 M a (q - 1)) :
    CL (G2 M r L n) a = CL M a ∧
    (argT M ρ a ≠ z ↔ argT (G2 M r L n) σ a ≠ z) := by
  have I := coreW C.S C.I
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hra : r < a := by have := (mem_children (cl_mem_children hcCL)).1; have := hca.le; omega
  have hqx := par_lt M 0 _ _ hq
  have haq : a < q := by have := hak.le; omega
  have haM : a < M.length := by omega
  have haN : a < (G2 M r L n).length := by
    have hl : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
    have hprod := Nat.mul_le_mul_right L hn
    omega
  have hcl := C_cl_eq C.std C.ne I hz h2 hlen hr hq hqr hn (show a < r + L by omega) (by omega) (by omega)
  refine ⟨hcl, ?_⟩
  rw [argT_ne_zero_iff I.cons I.good haM, argT_ne_zero_iff hCN hGN haN, hcl]

/-- Restore each full step after first restoring its tail derivation. -/
theorem chainPathS4_of_S5 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0) :
    ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 := by
  have I := coreW C.S C.I
  have restore : ∀ a, ChainPathS5 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a →
      Anc0 M c0 a → ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) a := by
    intro a hpath
    induction hpath with
    | base => intro _; exact .base
    | @counted a b e hside htail ih =>
      intro hca
      have hbCL : b ∈ CL M a := by rw [e.clM]; simp
      have hab := anc0_of_child (cl_mem_children hbCL)
      have hcb := hca.trans hab
      have htail4 := ih hcb
      obtain ⟨hclB, hnz⟩ := path_arguments_same_zero C hz h2 hlen hr hq hqr hn hCN hGN hCL hcb htail.anc
      have hstep : StepSide (qnS M ρ r L q) (ρ.v q) (ρ.v a)
          (spArg (ρ.v a) z (sumN (e.preM.map ρ.o))) (ρ.v b) (argT M ρ b)
          (σ.v b) (argT (G2 M r L n) σ b) := by
        by_cases hbk : b = q - 1
        · have hup := ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
          have hqx := par_lt M 0 _ _ hq
          have hrq := par_lt M 0 _ _ (par0_q_t2 C.std C.ne I hlen hr hq hqr)
          have hu : upg M b = some (b + 1) := by
            rw [hbk, Nat.sub_add_cancel (show 1 ≤ q by omega)]
            exact hup
          exact stepSide_endpoint I.r0p hu hclB _ _ _ _
        · by_cases hnil : CL M b = []
          · have hy : argT M ρ b = z := by simp [argT, hnil, sumN, spArg]
            have hy' : argT (G2 M r L n) σ b = z := by simp [argT, hclB, hnil, sumN, spArg]
            rw [hy, hy']
            exact stepSide_zero _ _ _ _ _ _
          · have hv := v_same_of_path_nonempty C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hcb htail4 hnil
            exact stepSide_of_core hv hnz (hside.core hbk hnil)
      exact .counted e ⟨hstep⟩ htail4
    | @bump a c e hside _ ih =>
      intro hca
      have hac := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
      exact .bump e hside (ih (hca.trans hac))
  exact restore c0 hp (Anc0.refl _)

/-- Restore the root's full step, including the empty-argument cases. -/
theorem rootStepSide_of_path_core {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hp : ChainPathS4 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0)
    (hcore : CL M c0 ≠ [] → RootStepCore (qnS M ρ r L q) (ρ.v q) (ρ.v r)
      (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v c0) (argT M ρ c0) (argT (G2 M r L n) σ c0)) :
    RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
      (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0) := by
  obtain ⟨hcl, hnz⟩ := path_arguments_same_zero C hz h2 hlen hr hq hqr hn hCN hGN hCL (Anc0.refl _) hp.anc
  by_cases hnil : CL M c0 = []
  · exact rootStepSide_of_nil hnil (hcl.trans hnil) _ _ _ _
  · have hv := v_same_of_path_nonempty C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL (Anc0.refl _) hp hnil
    exact rootStepSide_of_core hv hnz (hcore hnil)

theorem hC2PathR4_of_R5
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR5 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR4 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hcore⟩ := h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  have hp4 := chainPathS4_of_S5 C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hp
  exact ⟨pre, c0, hCL, hne, hp4, rootStepSide_of_path_core C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hp4 hcore⟩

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
    (hC2PathR5 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR5 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR5 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res56
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res55 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR4_of_R5 hC2PathR5) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res66
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res65 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR4_of_R5 hC2PathR5) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF






#print axioms Ytosk.AC2.trigger_second_iff
#print axioms Ytosk.AC2.stepSide_zero
#print axioms Ytosk.AC2.rootStepSide_zero
#print axioms Ytosk.AC2.stepSide_of_core
#print axioms Ytosk.AC2.rootStepSide_of_core
#print axioms Ytosk.AC2.argT_ne_zero_iff
#print axioms Ytosk.AC2.argT_upg_next
#print axioms Ytosk.AC2.bump_start_cl_nil
#print axioms Ytosk.AC2.rootStepSide_of_nil
#print axioms Ytosk.AC2.stepSide_endpoint
#print axioms Ytosk.AC2.v_same_of_path_nonempty
#print axioms Ytosk.AC2.path_arguments_same_zero
#print axioms Ytosk.AC2.chainPathS4_of_S5
#print axioms Ytosk.AC2.rootStepSide_of_path_core
#print axioms Ytosk.AC2.hC2PathR4_of_R5
#print axioms Ytosk.V3Main.SeedPF.translation_order_res56
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res66

import Ytosk.V3C2Sib

/-!
**`AccLePHi` from two shape facts** (2026-11-20).

`AccLePHi` (a high last summand `t ≥ Ω_{v(b)+1}` of the argument `y` of `o(b)`, and `acc < y`, give `acc ≤ P`) is replaced
by a narrower fact, measured on the 9 C2 sets, `graft_c0dup.json` and `graft_pathdup.json` (2,576 instances with earlier
counted children): with a high last summand and earlier counted children, the last of them, `d`, has `v(d) = v(b)` (at the
step of `r` for `c₀`: `v(d) = v(c₀)`), and `ψ_{v(a)}(0) < o(d)` (at `r` this is proved from `v(r) < v(c₀)`; at a counted link
`v(a) = v(b)` in all measured cases, and the argument of `o(d)` is nonzero). (A first form, "no earlier counted child at
a high counted link", is false on `graft_pathdup.json`: 1,056 links.) It gives `acc ≥ y`: the state after `d` is at least the high part of the argument of `o(d)` (`step_ge_hi`),
`o(c₀) ≤ o(d)` with the same subscript gives `y ≤ y_d`, the high part is monotone (`split_fst_le_of_le`), and `y` is its own
high part (`split_fst_eq_of_ge`).
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF AQS

/-! ## Terms -/

/-- After a child above `ψ_a(0)`, the state is at least the high part of the child's argument. -/
theorem step_ge_hi {a b s y : T} (hot : isOT (psi s y z) = true)
    (h2 : lt (psi a z z) (psi s y z) = true) :
    (split y (psi (succ s) z z)).1 ≤ step a b s y z := by
  have hhi : (split y (psi (succ s) z z)).1 ≤ y := by
    have h := le_app_self (split y (psi (succ s) z z)).1 (split y (psi (succ s) z z)).2
    rwa [split_app] at h
  unfold step
  by_cases ht : lt b y = true
  · rw [if_pos ⟨ht, h2⟩, H_eq hot]
    exact le_app_self _ _
  · rw [if_neg (fun h => ht h.1)]
    have hyb : y ≤ b := not_lt.mp ht
    have hba : b ≤ add b (psi s y z) := by
      have h := add_le_add_left b (z_le (psi s y z))
      rwa [add_z_right] at h
    exact le_trans hhi (le_trans hyb hba)

theorem split_fst_le_of_le {θ y y' : T} (h : y ≤ y') : (split y θ).1 ≤ (split y' θ).1 := by
  rcases lt_or_eq_of_le h with h | rfl
  · rcases split_mono θ h with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  · exact le_refl _

theorem split_fst_eq_of_ge {θ y : T} (h : ∀ q ∈ summands y, ¬ q < θ) : (split y θ).1 = y := by
  have h1 := split_app θ y
  rw [split_snd_z_of_ge h, app_z_right] at h1
  exact h1

/-- A standard sum whose last summand is at least `θ` has all summands at least `θ`. -/
theorem summands_ge_of_last {θ P t : T} (hot : isOT (app P t) = true) (ht : Single t) (hθ : θ ≤ t) :
    ∀ q ∈ summands (app P t), ¬ q < θ := by
  obtain ⟨_, w, x, rfl⟩ := ht
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have h := summand_ge_of_app hot hq
    exact not_lt.mpr (le_trans hθ h)
  · simp [summands] at hq
    subst hq
    exact not_lt.mpr hθ

/-! ## The step of `r` for `c₀` -/

theorem accLePHi_root {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {r c0 : Nat} {pre : List Nat}
    (hrM : r < M.length) (hCL : CL M r = pre ++ [c0])
    (hsame : ∀ pre' d, pre = pre' ++ [d] → ∀ P t, argT M ρ c0 = app P t → Single t →
      psi (succ (ρ.v c0)) z z ≤ t →
        ρ.v d = ρ.v c0 ∧ lt (psi (ρ.v r) z z) (psi (ρ.v d) (argT M ρ d) z) = true) (Y' : T) :
    AccLePHi (ρ.v c0) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT M ρ c0) Y' := by
  intro P t t' hy _ ht _ hhi hlt
  rcases List.eq_nil_or_concat pre with hpre | ⟨pre', d, hpre⟩
  · subst hpre
    exact z_le P
  · rw [List.concat_eq_append] at hpre
    subst hpre
    obtain ⟨hvd, h2⟩ := hsame pre' d rfl P t hy ht hhi
    have hdCL : d ∈ CL M r := by rw [hCL]; simp
    have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
    have hdM := (mem_children (cl_mem_children hdCL)).2
    have hcM := (mem_children (cl_mem_children hcCL)).2
    have hod : ρ.o d = psi (ρ.v d) (argT M ρ d) z := o_cl_eq hC hG hdM
    have hoc : ρ.o c0 = psi (ρ.v c0) (argT M ρ c0) z := o_cl_eq hC hG hcM
    have hotd : isOT (psi (ρ.v d) (argT M ρ d) z) = true := by rw [← hod]; exact hG.ot_o d hdM
    have hotc : isOT (psi (ρ.v c0) (argT M ρ c0) z) = true := by rw [← hoc]; exact hG.ot_o c0 hcM
    obtain ⟨hsM, hpM⟩ := cl_vals hC hG hrM
    rw [hCL, List.map_append, List.map_append, List.map_singleton, List.map_singleton, hod, hoc] at hsM hpM
    -- the state after `d`
    have hs' : ∀ u ∈ pre'.map ρ.o ++ [psi (ρ.v d) (argT M ρ d) z], Single u :=
      fun u hu => hsM u (List.mem_append_left _ hu)
    have hp' : (pre'.map ρ.o ++ [psi (ρ.v d) (argT M ρ d) z]).Pairwise (fun a b => b ≤ a) :=
      (List.pairwise_append.mp hpM).1
    have hacc : spArg (ρ.v r) z (sumN ((pre' ++ [d]).map ρ.o)) =
        step (ρ.v r) (spArg (ρ.v r) z (sumN (pre'.map ρ.o))) (ρ.v d) (argT M ρ d) z := by
      rw [List.map_append, List.map_singleton, hod, spArg_snoc hs' hp']
    have hI := step_ge_hi (b := spArg (ρ.v r) z (sumN (pre'.map ρ.o))) hotd h2
    rw [← hacc, hvd] at hI
    -- `o(c₀) ≤ o(d)` with the same subscript
    have hle : psi (ρ.v c0) (argT M ρ c0) z ≤ psi (ρ.v d) (argT M ρ d) z :=
      (List.pairwise_append.mp hpM).2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) _
        (List.mem_singleton_self _)
    rw [hvd] at hle
    have hyy : argT M ρ c0 ≤ argT M ρ d := by
      rcases lt_or_eq_of_le hle with h | h
      · rcases psi_lt_psi.mp h with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩
        · exact absurd h1 (lt_irrefl _)
        · exact le_of_lt h1
        · exact absurd h1 (lt_irrefl _)
      · simp only [psi.injEq] at h
        exact le_of_eq h.2.1
    have hmono := split_fst_le_of_le (θ := psi (succ (ρ.v c0)) z z) hyy
    have hoty : isOT (argT M ρ c0) = true := isOT_arg hotc
    have hself : (split (argT M ρ c0) (psi (succ (ρ.v c0)) z z)).1 = argT M ρ c0 := by
      apply split_fst_eq_of_ge
      rw [hy]
      rw [hy] at hoty
      exact summands_ge_of_last hoty ht hhi
    rw [hself] at hmono
    exact absurd hlt (not_lt.mpr (le_trans hmono hI))

/-! ## The counted links -/

structure CountSideR9 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  tgt : b ≠ k → CL M b ≠ []
  hiSame : b ≠ k → CL M b ≠ [] → ∀ pre' d, e.preM = pre' ++ [d] → ∀ P t, argT M ρ b = app P t → Single t →
    psi (succ (ρ.v b)) z z ≤ t →
      ρ.v d = ρ.v b ∧ lt (psi (ρ.v a) z z) (psi (ρ.v d) (argT M ρ d) z) = true

theorem CountSideR9.toR8 {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a b : Nat} {e : CountLink M N a b}
    (hC : Cons M ρ) (hG : Good3 M ρ)
    (h : CountSideR9 M N ρ σ s a0 k a b e) : CountSideR8 M N ρ σ s a0 k a b e := by
  refine ⟨h.tgt, ?_⟩
  intro hbk hcl
  have hbCL : b ∈ CL M a := by rw [e.clM]; simp
  have haM : a < M.length := by
    have hc := cl_mem_children hbCL
    have := (mem_children hc).1; have := (mem_children hc).2; omega
  exact accLePHi_root hC hG haM e.clM (h.hiSame hbk hcl) _

inductive ChainPathC9 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathC9 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR9 M N ρ σ s a0 k a b e →
      ChainPathC9 M N ρ σ s a0 k b → ChainPathC9 M N ρ σ s a0 k a

theorem ChainPathC9.toC {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ)
    (hp : ChainPathC9 M N ρ σ s a0 k a) : ChainPathC M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | counted e h _ ih => exact .counted e (h.toR8 hC hG) ih

/-- The fact at the step of `r` for `c₀`. -/
def RootHiSame (M : Mat) (ρ : Valn) (pre : List Nat) (c0 : Nat) : Prop :=
  CL M c0 ≠ [] → ∀ pre' d, pre = pre' ++ [d] → ∀ P t, argT M ρ c0 = app P t → Single t →
    psi (succ (ρ.v c0)) z z ≤ t → ρ.v d = ρ.v c0

/-- The leaf: the sibling chain, or the counted path with the two shape facts in place of `AccLePHi`. -/
def C2ChainPathR11 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ SibChain M r c0 q) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC9 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem pt_R10_of_R11 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (hSib3 : HSibColV3) (h : C2ChainPathR11 M ρ r L q) : C2ChainPathR10 M ρ r L q := by
  rcases h with hsib | h9
  · exact Or.inl hsib
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h9 n hn σ hCN hGN
    have I := coreW C.S C.I
    refine ⟨pre, c0, hCL, hne, ?_, ?_⟩
    · rcases hp with hp | hb
      · exact Or.inl (hp.toC I.cons I.good)
      · exact Or.inr hb
    · intro hnil
      have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
      have hc := cl_mem_children hcCL
      have hrM : r < M.length := by have := (mem_children hc).1; have := (mem_children hc).2; omega
      have hXM := (sInvXJ_std C.std C.ne).1
      have hW : SibColW M ρ := sibColW_of_U hXM I.cons I.good
        (sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib3 M ρ rk C.std C.ne I.cons I.rank I.good))
      have ha0 := c0_v_ge_q C.std C.ne I hlen hr hq hqr hncl hW hCL
      have hsa := qn_vqlt C.std C.ne I hlen hr hq hqr
      have hvr : ρ.v r < ρ.v c0 := lt_of_lt_of_le (lt_trans (qnS_gt M ρ r L q) hsa) ha0
      exact accLePHi_root I.cons I.good hrM hCL
        (fun pre' d hp P t hy ht hhi => by
          have hvd := hroot hnil pre' d hp P t hy ht hhi
          exact ⟨hvd, psi_lt_psi.mpr (Or.inl (by rw [hvd]; exact hvr))⟩) _

theorem hCutB_of_R11 (hSib3 : HSibColV3) (h : T2AtV3 (fun M ρ => C2At C2ChainPathR11 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2QCutB M ρ) :=
  hCutB_of_R10 hSib3 (fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    pt_R10_of_R11 C hlen hr hq hqr hncl hSib3 (h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu))

theorem hVF21_of_R11 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (h : T2AtV3 (fun M ρ => C2At C2ChainPathR11 M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ) := fun M ρ rk C hz h2 =>
  ⟨hC2r_QPF_of_below_cutB hBXU2 hSib3 (hCutB_of_R11 hSib3 h) M ρ rk C hz h2,
   hC2r_QVF_of_below_cutB hBXU2 hSib3 (hCutB_of_R11 hSib3 h) M ρ rk C hz h2⟩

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
    (hC2PathR11 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR11 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR11 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res62
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res47 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R11 hBXU2 hSib3 hC2PathR11)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R11 hSib3 hC2PathR11)) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res72
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res57 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hVF21_of_R11 hBXU2 hSib3 hC2PathR11)
    (AC2.hC2R4_of_cutB (AC2.hCutB_of_R11 hSib3 hC2PathR11)) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.step_ge_hi
#print axioms Ytosk.AC2.accLePHi_root
#print axioms Ytosk.AC2.pt_R10_of_R11
#print axioms Ytosk.AC2.hCutB_of_R11
#print axioms Ytosk.V3Main.SeedPF.translation_order_res62
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res72

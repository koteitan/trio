import Ytosk.V3QNSeedW

namespace Ytosk
open T Classical

/-- Only the own-level bound is needed by the qn seed frames. -/
def T2SeedQNDomV (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  ∀ g ∈ comps (ρ.v r) (qnS M ρ r L q),
    g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ t2B (ρ.v r) ρ Lc

namespace V3Main.SeedPF
open WfExQ1 WfExQ2 G

theorem t2SeedQNDomV_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q]) :
    T2SeedQNDomV M ρ r L q Lc := by
  intro g hg
  rcases AQN.t2VRAQNDomN_holds hM hS I hlen hr hq hqr hCL
      (ρ.v r) (Or.inl rfl) (fun h => lt_irrefl' _ h) g hg with h | h | ⟨d, hd, _⟩
  · exact Or.inl h
  · exact Or.inr (h.resolve_right (fun h => h.1 rfl))
  · rw [comps_self_nil (I.good.ot_v r (by omega))] at hd
    simp at hd

end V3Main.SeedPF
end Ytosk

namespace Ytosk
open T Classical WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem seed_frames_qn3W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (R : Res3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) (hRes : T2SeedQNRes M ρ r L q Lc)
    (hDom : T2SeedQNDomV M ρ r L q Lc)
    {τ0 : Valn} (hC0 : Cons (M.take (r + L)) τ0) (hR0 : ∃ rk0, Rk (M.take (r + L)) rk0) :
    ∀ i, (i = r ∨ i = q) → G.SeedFr QVSF M r L i ∧ G.SeedFr QFO M r L i ∧ G.SeedFr QFCo M r L i := by
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hs'ot : isOT (qnS M ρ r L q) = true := qnS_ot I hrM L q
  have hVs' : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hQV := clField_of_vsmallF I.cons I.good I.vs r hrM
  have hQO : CLField QFO M ρ := I.fo
  have hQC := clField_QFCo I.good I.fc r hrM
  intro i hi
  refine ⟨fun n hn hGlow σ hCN hGN => ?_, fun n hn hGlow σ hCN hGN => ?_, fun n hn hGlow σ hCN hGN => ?_⟩
  all_goals
    obtain ⟨ft, hCLN, hCLNq, hvr, hLc, hvx, hvq, hoq, hhigh, hfc⟩ :=
      seed_last_qnAll hM hS I R hz h2 hlen hr hq hqr hCLM hRes hC0 hR0 n hn hGlow σ hCN
    have hxN : r + L < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n).length := by
      rw [TRIO.gexp_length hlen]
      have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
      omega
    have hqN : q < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n).length := by omega
    obtain ⟨y0, hy0⟩ := o_psi_sub hCN hxN
    rw [sf_ot (hGN.ot_v _ hxN), hvx] at hy0
    have hfrq : ∀ {Q : T → List T → T → Prop}, Q (σ.v q) [] (σ.o (r + L)) →
        ∀ (Lc' : List Nat) (c : Nat) (R' : List Nat),
          CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) q =
            Lc' ++ c :: R' → Q (σ.v q) (Lc'.map σ.o) (σ.o c) := by
      intro Q h Lc' c R' hCL
      rw [hCLNq] at hCL
      rcases Lc' with _ | ⟨a, l⟩
      · simp at hCL; rw [← hCL.1]; exact h
      · simp at hCL
    rcases hi with hi | hi <;> subst i
  · -- VSmallF, the frames of `r`
    refine G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQV Lc' c R' h) ?_
    rw [hoq]
    intro s y hsy g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    exact hDom g hg
  · -- VSmallF, the frame of `q`: the subscript is `v(q)`, which has no components at its own level
    refine hfrq ?_
    rw [hy0, hvq]
    intro s y hsy g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    rw [comps_eq_nil_of_lev (fun q hq => lev_lt_of_summand hs'ot hq)] at hg; simp at hg
  · -- FrameOT, the frames of `r`
    exact G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQO r hrM Lc' c R' h)
      (hQO r hrM Lc q [] hCLM)
  · -- FrameOT, the frame of `q`
    refine hfrq ?_
    show isOT (psi (σ.v q) (spArg (σ.v q) z (sumN ([] : List T))) z) = true
    rw [G.spArg_nil, hvq]
    exact isOT_psi_zz hs'ot
  · -- FrameClosed, the frames of `r`
    refine G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQC Lc' c R' h) ⟨hGN.ot_o q hqN, ?_⟩
    rw [hoq]
    intro s y hsy _
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, rfl, -⟩ := hsy
    rw [H_of_high hs'ot hhigh]
    obtain ⟨X, _, hX⟩ := hfc
    rw [hX]
    exact frameDomW_seed_prefix (le_of_lt hVs')
  · -- FrameClosed, the frame of `q`: the child's subscript is `v(q)`
    refine hfrq ⟨hGN.ot_o _ hxN, ?_⟩
    rw [hy0, hvq]
    intro s y hsy _
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    exact FrameDom.toW (frameDom_self (fun u _ => by rw [G.spArg_nil]; rfl))
end Ytosk

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem seed_frames_qn3V3W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) (hRes : QNRel M ρ r L q Lc)
    (hDom : T2SeedQNDomV M ρ r L q Lc)
    {τ0 : Valn} (hC0 : Cons (M.take (r + L)) τ0) (hR0 : ∃ rk0, Rk (M.take (r + L)) rk0) :
    ∀ i, (i = r ∨ i = q) → G.SeedFr QVSF M r L i ∧ G.SeedFr QFO M r L i ∧ G.SeedFr QFCo M r L i := by
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hs'ot : isOT (qnS M ρ r L q) = true := qnS_ot I hrM L q
  have hVs' : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hQV := clField_of_vsmallF I.cons I.good I.vs r hrM
  have hQO : CLField QFO M ρ := I.fo
  have hQC := clField_QFCo I.good I.fc r hrM
  intro i hi
  refine ⟨fun n hn hGlow σ hCN hGN => ?_, fun n hn hGlow σ hCN hGN => ?_, fun n hn hGlow σ hCN hGN => ?_⟩
  all_goals
    obtain ⟨ft, hCLN, hCLNq, hvr, hLc, hvx, hvq, hoq, hhigh, hfc⟩ :=
      seed_last_qnV3All hM hS I Ctx hz h2 hlen hr hq hqr hCLM hRes hC0 hR0 n hn hGlow σ hCN
    have hxN : r + L < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n).length := by
      rw [TRIO.gexp_length hlen]
      have : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
      omega
    have hqN : q < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) n).length := by omega
    obtain ⟨y0, hy0⟩ := o_psi_sub hCN hxN
    rw [sf_ot (hGN.ot_v _ hxN), hvx] at hy0
    have hfrq : ∀ {Q : T → List T → T → Prop}, Q (σ.v q) [] (σ.o (r + L)) →
        ∀ (Lc' : List Nat) (c : Nat) (R' : List Nat),
          CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) q =
            Lc' ++ c :: R' → Q (σ.v q) (Lc'.map σ.o) (σ.o c) := by
      intro Q h Lc' c R' hCL
      rw [hCLNq] at hCL
      rcases Lc' with _ | ⟨a, l⟩
      · simp at hCL; rw [← hCL.1]; exact h
      · simp at hCL
    rcases hi with hi | hi <;> subst i
  · -- VSmallF, the frames of `r`
    refine G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQV Lc' c R' h) ?_
    rw [hoq]
    intro s y hsy g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    exact hDom g hg
  · -- VSmallF, the frame of `q`: the subscript is `v(q)`, which has no components at its own level
    refine hfrq ?_
    rw [hy0, hvq]
    intro s y hsy g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    rw [comps_eq_nil_of_lev (fun q hq => lev_lt_of_summand hs'ot hq)] at hg; simp at hg
  · -- FrameOT, the frames of `r`
    exact G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQO r hrM Lc' c R' h)
      (hQO r hrM Lc q [] hCLM)
  · -- FrameOT, the frame of `q`
    refine hfrq ?_
    show isOT (psi (σ.v q) (spArg (σ.v q) z (sumN ([] : List T))) z) = true
    rw [G.spArg_nil, hvq]
    exact isOT_psi_zz hs'ot
  · -- FrameClosed, the frames of `r`
    refine G.seed_frames_lift hCLM hCLN hvr hLc (fun Lc' c R' h => hQC Lc' c R' h) ⟨hGN.ot_o q hqN, ?_⟩
    rw [hoq]
    intro s y hsy _
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, rfl, -⟩ := hsy
    rw [H_of_high hs'ot hhigh]
    obtain ⟨X, _, hX⟩ := hfc
    rw [hX]
    exact frameDomW_seed_prefix (le_of_lt hVs')
  · -- FrameClosed, the frame of `q`: the child's subscript is `v(q)`
    refine hfrq ⟨hGN.ot_o _ hxN, ?_⟩
    rw [hy0, hvq]
    intro s y hsy _
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    exact (frameDom_self (fun u _ => by rw [G.spArg_nil]; rfl)).toW
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.t2SeedQNDomV_holds
#print axioms Ytosk.seed_frames_qn3W
#print axioms Ytosk.V3Main.SeedPF.seed_frames_qn3V3W

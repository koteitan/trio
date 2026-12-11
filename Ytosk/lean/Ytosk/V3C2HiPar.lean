/-
**The shape field `hiShape` from row-1 parents** (2026-12-11).

At every link of the C2 path where the premise of `hiShape` holds (2,056 links, `probe_hiwhy.py` mode `R` of
`c2-chain-path`), the link is the first one, `a = c₀`, and the target `b` and the last earlier counted sibling `d`
have `P_1(b) = P_1(d) = r`.  That gives `hiShape`:
* a child `y` of `c₀` with `P_1(y) = r` has `e1(y) ≤ e1(c₀)` (otherwise `P_1(y) = c₀`, `par1_of_child`);
* `b` lies on the path to `k = q − 1`, so `e1(b) ≥ e1(k) = e1(c₀)` (`par1_between`, `c2_anchor_facts`);
  `d < b` are siblings, so `e1(d) ≥ e1(b)` (`SibDec`);
* with `e1(y) = e1(c₀)`, row 2 equal to `1` would make the column `bump(c₀)`, which a counted child does not have;
so `col(b) = col(d) = (e0(c₀) + 1, e1(c₀), 0)` (`c0_child_col`), and `upg(b) = c₀` (`upg_of_anc_target`, as in
`anchor_le_nonbump`).  The path `ChainPathC12` carries `r` and `c₀`; `C2ChainPathR17` with it gives `C2ChainPathR16`.
Top theorems `translation_order_res91`, `translation_surj_res101`.
-/
import Ytosk.V3C2HiShape

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfT2X G V3Main V3Main.SeedPF

theorem counted_of_cl {M : Mat} {i c : Nat} (h : c ∈ CL M i) : Counted M i c := by
  unfold CL at h; exact of_decide_eq_true (List.mem_filter.mp h).2

/-- A child `y` of `c₀` with `P_1(y) = r` (`r` above `c₀`) has `e1(y) ≤ e1(c₀)`. -/
theorem c0_child_e1_le {M : Mat} {r c0 y : Nat} (hp1c : par M 1 c0 = some r)
    (hych : y ∈ children M c0) (hp1y : par M 1 y = some r) : entry M 1 y ≤ entry M 1 c0 := by
  have hpy : par M 0 y = some c0 := (mem_children_iff.mp hych).2
  have hrc0 : r < c0 := par_lt M 1 c0 r hp1c
  by_contra hlt
  have := par1_of_child hpy (by omega)
  rw [hp1y] at this
  cases this
  omega

/-- A counted child `y` of `c₀` with `e1(y) = e1(c₀)` has the column `(e0(c₀) + 1, e1(c₀), 0)`. -/
theorem c0_child_col {M : Mat} (hZ2 : Z2 M) (hR0 : R0P M) {c0 y : Nat}
    (hych : y ∈ children M c0) (hcy : Counted M c0 y) (h1 : entry M 1 y = entry M 1 c0) :
    col M y = (entry M 0 c0 + 1, entry M 1 c0, 0) := by
  have hpy : par M 0 y = some c0 := (mem_children_iff.mp hych).2
  have h0 : entry M 0 y = entry M 0 c0 + 1 := hR0 y c0 hpy
  have h2 : entry M 2 y = 0 := by
    have hz := hZ2 y
    by_contra h2
    have h21 : entry M 2 y = 1 := by omega
    apply hcy.1
    rw [entry_col M y, h0, h1, h21]
    rfl
  rw [entry_col M y, h0, h1, h2]

/-- The shape at a high counted link, with the root `r` and the anchor `c₀`. -/
structure CountSideR12 (M N : Mat) (ρ σ : Valn) (s a0 : T) (r c0 k a b : Nat) (e : CountLink M N a b) : Prop where
  hiPar : b ≠ k → CL M b ≠ [] → ∀ pre' d, e.preM = pre' ++ [d] → ∀ P t, argT M ρ b = app P t → Single t →
    psi (succ (ρ.v b)) z z ≤ t →
      a = c0 ∧ par M 1 b = some r ∧ par M 1 d = some r ∧ CL M d ≠ []

/-- **`hiShape` from `hiPar`**, given the anchor facts of `c₀` and that `b` lies above `k`. -/
theorem CountSideR12.toR11 {M N : Mat} {ρ σ : Valn} {s a0 : T} {r c0 k a b : Nat} {e : CountLink M N a b}
    (hZ2 : Z2 M) (hR0 : R0P M) (hSD : SibDec M)
    (hp1c : par M 1 c0 = some r) (hcol : col M c0 = (entry M 0 r + 1, entry M 1 k, entry M 2 r + 1))
    (hp1k : par M 1 k = some r) (hbk : Anc0 M b k) (h : CountSideR12 M N ρ σ s a0 r c0 k a b e) :
    CountSideR11 M N ρ σ s a0 k a b e := by
  refine ⟨?_⟩
  intro hbk' hcl pre' d hpre P t harg ht hhi
  obtain ⟨hac, hp1b, hp1d, hcld⟩ := h.hiPar hbk' hcl pre' d hpre P t harg ht hhi
  subst hac
  have hCL : CL M a = pre' ++ [d] ++ [b] := by rw [e.clM, hpre]
  have hbCL : b ∈ CL M a := by rw [hCL]; simp
  have hdCL : d ∈ CL M a := by rw [hCL]; simp
  have hbch := cl_mem_children hbCL
  have hdch := cl_mem_children hdCL
  have hsorted : (CL M a).Pairwise (· < ·) := (children_sorted M a).filter _
  have hdb : d < b := by
    rw [hCL] at hsorted
    exact (List.pairwise_append.mp hsorted).2.2 d (by simp) b (by simp)
  have hab : a < b := (mem_children hbch).1
  have hrc0 : r < a := par_lt M 1 a r hp1c
  -- the column of `b`
  have h1c : entry M 1 a = entry M 1 k := e1_of_col hcol
  have hb1le := c0_child_e1_le hp1c hbch hp1b
  have hb1ge : entry M 1 k ≤ entry M 1 b := par1_between hp1k b hbk (by omega)
  have hcolb := c0_child_col hZ2 hR0 hbch (counted_of_cl hbCL) (by omega)
  -- the column of `d`
  have hd1le := c0_child_e1_le hp1c hdch hp1d
  have hle := sib_le_lt hSD hdch hbch hdb
  have hd0 : entry M 0 d = entry M 0 a + 1 := hR0 d a (mem_children_iff.mp hdch).2
  have hd1ge : entry M 1 a ≤ entry M 1 d := by
    unfold colLe at hle
    rw [hcolb, entry_col M d] at hle
    dsimp only at hle
    omega
  have hcold := c0_child_col hZ2 hR0 hdch (counted_of_cl hdCL) (by omega)
  -- the upgrade of `b`
  have hbM : b + 1 < M.length := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hcl
    have := mem_children (cl_mem_children hc)
    omega
  have hbne : b ≠ k := hbk'
  have hnext := hR0 (b + 1) b (child_succ hbk hbne)
  have hb0 : entry M 0 b = entry M 0 a + 1 := e0_of_col hcolb
  have ha0 : entry M 0 a = entry M 0 r + 1 := e0_of_col hcol
  have hb2 : entry M 2 b = 0 := by have := congrArg (fun q => q.2.2) hcolb; simpa [entry_col] using this
  have hb1 : entry M 1 b ≠ 0 := by have := par1_entry_lt hp1b; omega
  have hup : upg M b = some a := upg_of_anc_target hbM hb1 hb2 hp1b hp1c
    (by rw [hcol]; congr 2; omega) (anc0_of_child hbch) (by omega) (by omega)
  exact ⟨by rw [hcold, hcolb], hup, hcld⟩

/-- The counted path with the field `hiPar`, carrying the root `r` and the anchor `c₀`. -/
inductive ChainPathC12 (M N : Mat) (ρ σ : Valn) (s a0 : T) (r c0 k : Nat) : Nat → Prop
  | base : ChainPathC12 M N ρ σ s a0 r c0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR12 M N ρ σ s a0 r c0 k a b e →
      ChainPathC12 M N ρ σ s a0 r c0 k b → ChainPathC12 M N ρ σ s a0 r c0 k a

theorem ChainPathC12.anc {M N : Mat} {ρ σ : Valn} {s a0 : T} {r c0 k a : Nat}
    (hp : ChainPathC12 M N ρ σ s a0 r c0 k a) : Anc0 M a k := by
  induction hp with
  | base => exact Anc0.refl _
  | @counted a' b' e _ _ ih =>
    have hbCL : b' ∈ CL M a' := by rw [e.clM]; simp
    exact (anc0_of_child (cl_mem_children hbCL)).trans ih

theorem ChainPathC12.toC11 {M N : Mat} {ρ σ : Valn} {s a0 : T} {r c0 k a : Nat}
    (hZ2 : Z2 M) (hR0 : R0P M) (hSD : SibDec M)
    (hp1c : par M 1 c0 = some r) (hcol : col M c0 = (entry M 0 r + 1, entry M 1 k, entry M 2 r + 1))
    (hp1k : par M 1 k = some r) (hp : ChainPathC12 M N ρ σ s a0 r c0 k a) :
    ChainPathC11 M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | counted e h rest ih => exact .counted e (h.toR11 hZ2 hR0 hSD hp1c hcol hp1k rest.anc) ih

/-- **The leaf with row-1 parents:** `C2ChainPathR16` with `ChainPathC12`. -/
def C2ChainPathR17 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC12 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) r c0 (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem hC2PathR16_of_R17 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR17 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR16 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I := coreW C.S C.I
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with htop | h'
  · exact Or.inl htop
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h' n hn σ hCN hGN
    refine ⟨pre, c0, hCL, hne, ?_, hroot⟩
    rcases hp with hp | hb
    · left
      obtain ⟨hp1k, hp1c, hcol⟩ := c2_anchor_facts C.std C.ne I hlen hr hq hqr hncl hCL hp.anc
      exact hp.toC11 I.z2 I.r0p I.sd hp1c hcol hp1k
    · exact Or.inr hb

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
    (hC2PathR17 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR17 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ9 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ9 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR17 hInL hChZ9 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C2ChainPathR17`** (2026-12-11): the shape field `hiShape` from the row-1 parents
(`hC2PathR16_of_R17`). -/
theorem translation_order_res91
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res90 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR16_of_R17 hC2PathR17) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res101
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res100 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR16_of_R17 hC2PathR17) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.CountSideR12.toR11
#print axioms Ytosk.AC2.hC2PathR16_of_R17
#print axioms Ytosk.V3Main.SeedPF.translation_order_res91
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res101

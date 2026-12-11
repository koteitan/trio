/-
**The shape fact `tgt` of `C2ChainPathR14` is free** (2026-12-11).

At a counted link `a → b` of the path from `c₀` down to `q − 1` (`ChainPathC9`), the field `tgt` of `CountSideR9` asks
`b ≠ q − 1 → CL_M(b) ≠ []`.  The path goes on from `b` to `q − 1`; when `b ≠ q − 1` it goes on with a counted link
`b → b′`, whose `CL_M(b) = pre ++ [b′]` is not empty.  So the path with the field `hiSame` alone (`ChainPathC10`) gives
`ChainPathC9` (`ChainPathC10.toC9`), and `C2ChainPathR15` (`C2ChainPathR14` with `ChainPathC10`) gives `C2ChainPathR14`.
-/
import Ytosk.V3C1LevA

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfT2X G V3Main V3Main.SeedPF

/-- `CountSideR9` without `tgt`. -/
structure CountSideR10 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k a b : Nat) (e : CountLink M N a b) : Prop where
  hiSame : b ≠ k → CL M b ≠ [] → ∀ pre' d, e.preM = pre' ++ [d] → ∀ P t, argT M ρ b = app P t → Single t →
    psi (succ (ρ.v b)) z z ≤ t →
      ρ.v d = ρ.v b ∧ lt (psi (ρ.v a) z z) (psi (ρ.v d) (argT M ρ d) z) = true

/-- The counted path with the field `hiSame` only. -/
inductive ChainPathC10 (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathC10 M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR10 M N ρ σ s a0 k a b e →
      ChainPathC10 M N ρ σ s a0 k b → ChainPathC10 M N ρ σ s a0 k a

/-- A path that does not stop at its start begins with a counted link, so its start has counted children. -/
theorem ChainPathC10.cl_ne {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathC10 M N ρ σ s a0 k a) : a ≠ k → CL M a ≠ [] := by
  cases hp with
  | base => intro h; exact absurd rfl h
  | counted e _ _ => intro _; rw [e.clM]; simp

theorem ChainPathC10.toC9 {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathC10 M N ρ σ s a0 k a) : ChainPathC9 M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | counted e h rest ih => exact .counted e ⟨rest.cl_ne, h.hiSame⟩ ih

/-- **The leaf without `tgt`:** `C2ChainPathR14` with `ChainPathC10`. -/
def C2ChainPathR15 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC10 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiSame M ρ pre c0)

theorem c2ChainPathR14_of_R15 {M : Mat} {ρ : Valn} {r L q : Nat} (h : C2ChainPathR15 M ρ r L q) :
    C2ChainPathR14 M ρ r L q := by
  rcases h with htop | h
  · exact Or.inl htop
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h n hn σ hCN hGN
    exact ⟨pre, c0, hCL, hne, hp.imp (fun hp => hp.toC9) id, hroot⟩

theorem hC2PathR14_of_R15 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR15 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR14 M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2ChainPathR14_of_R15 (h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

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
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hAncY : T2AtV3 (fun M ρ => ACpF.C1AncRwY M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hAncY hLast2 hCopy hKG3

/-- **The top theorem with `C2ChainPathR15`** (2026-12-11): `res71` with the C2 leaf without the field `tgt`
(`hC2PathR14_of_R15`). -/
theorem translation_order_res72
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res71 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR14_of_R15 hC2PathR15) hInL
    hAncY hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res82
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res81 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR14_of_R15 hC2PathR15) hInL
    hAncY hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.ChainPathC10.toC9
#print axioms Ytosk.AC2.hC2PathR14_of_R15
#print axioms Ytosk.V3Main.SeedPF.translation_order_res72
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res82

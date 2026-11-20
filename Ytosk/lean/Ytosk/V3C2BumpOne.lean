import Ytosk.V3C2AccLe

/-!
**The C2 path with a bump link has one shape** (2026-11-20).

Measured on the 9 C2 sets and on 792 C2 matrices from the prefixes of their expansions: the path from `c₀` down
to `q − 1` is either made of counted links only, or it is the one bump link `c₀ → c₀ + 1 → c₀ + 2 = q − 1`, where
`c₀ + 1` is the only child of `c₀` (its bump child) and `c₀ + 2` the only child of `c₀ + 1`. At that one link the value
fields of `BumpSideR2` are statements about `Ω_{v_M(q)}`, `Ω_{s′}` and `v_M(r)`, proved here. So the leaf
`C2ChainPathR8` follows from `C2ChainPathR9`, which asks the shape in place of the bump fields.
-/

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- The path of one bump link: `c₀`, its only child `c₀ + 1` (the bump child), and the only child
`c₀ + 2 = q − 1` of `c₀ + 1`. -/
def BumpOne (M : Mat) (c0 q : Nat) : Prop :=
  children M c0 = [c0 + 1] ∧ col M (c0 + 1) = bump M c0 ∧ children M (c0 + 1) = [c0 + 2] ∧
    c0 + 2 = q - 1

/-- A path of counted links only. -/
inductive ChainPathC (M N : Mat) (ρ σ : Valn) (s a0 : T) (k : Nat) : Nat → Prop
  | base : ChainPathC M N ρ σ s a0 k k
  | counted {a b} (e : CountLink M N a b) : CountSideR8 M N ρ σ s a0 k a b e →
      ChainPathC M N ρ σ s a0 k b → ChainPathC M N ρ σ s a0 k a

theorem ChainPathC.toS8 {M N : Mat} {ρ σ : Valn} {s a0 : T} {k a : Nat}
    (hp : ChainPathC M N ρ σ s a0 k a) : ChainPathS8 M N ρ σ s a0 k a := by
  induction hp with
  | base => exact .base
  | counted e h _ ih => exact .counted e h ih

/-- `C2ChainPathR8` with the shape of the path in place of the bump fields: counted links only, or one bump link. -/
def C2ChainPathR9 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 ∨ BumpOne M c0 q) ∧
      (CL M c0 ≠ [] → AccLePHi (ρ.v c0) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (argT M ρ c0) (argT (G2 M r L n) σ c0))

/-! ## Terms at the one bump link -/

theorem retained_z (s X X' : T) : Retained s z X X' :=
  ⟨z, rfl, rfl, fun _ h => by simp [summands] at h⟩

theorem omegaSide_Om (X w : T) : OmegaSide X (psi w z z) := by
  intro w' b c b' _ h hb'
  simp only [psi.injEq] at h
  exact absurd h.2.1.symm hb'

theorem omega_Om_pos {w : T} (hw : z < w) : omega (psi w z z) = psi w z z := by
  apply omega_Om
  intro h
  have h' : psi w z z < psi z (psi one z z) z := h
  rcases psi_lt_psi.mp h' with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr (z_le w))
  · exact absurd h1 (ne_of_gt hw)
  · exact absurd h1 (ne_of_gt hw)

theorem add_Om_absorb {V w : T} (hV : V < psi w z z) : add V (psi w z z) = psi w z z := by
  cases V with
  | z => rfl
  | psi a b c =>
    have hh : psi a b z ≤ psi a b c := head_le_self (psi a b c)
    have h : lt (psi a b z) (psi w z z) = true := lt_of_le_of_lt hh hV
    simp only [add, h, if_true]

theorem retained_Om {s V a a' : T} (hV : V < psi a' z z) (ha : a' ≤ a) :
    Retained s V (psi a z z) (psi a' z z) :=
  ⟨z, by rw [add_Om_absorb (lt_of_lt_of_le hV (le_psi_sub ha))]; rfl,
    by rw [add_Om_absorb hV]; rfl, fun _ h => by simp [summands] at h⟩

/-- **The one bump link gives the derivation of `C2ChainPathR8`.** -/
theorem bumpOne_path {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0]) (hb : BumpOne M c0 q) :
    ChainPathS8 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) (q - 1) c0 := by
  obtain ⟨hch0, hcol, hch1, hk⟩ := hb
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hx : M.length - 1 = r + L := by omega
  have hxM : r + L < M.length := by omega
  -- the invariants of `N = M[n]`, as in `c2QCutB_of_pathR`
  have hexp : expand M n = G2 M r L n := by
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have he := expand_eq_gexp M n (by omega) hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at he
    simpa only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] using he
  have hNstd : Std (G2 M r L n) := by rw [← hexp]; exact Std.exp n C.std
  have hNne : G2 M r L n ≠ SRO := by
    rw [← hexp]
    exact expand_ne_SRO C.std n
  have hXN := (sInvXJ_std hNstd hNne).1
  have hlenN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hprod := Nat.mul_le_mul_right L hn
  have hMN : M.length ≤ (G2 M r L n).length := by rw [hlenN]; omega
  -- the shape in `N`
  have hc1x : c0 + 1 < r + L := by omega
  have hc0x : c0 < r + L := by omega
  have hchN0 : children (G2 M r L n) c0 = [c0 + 1] := by
    rw [c2_children_same hlen hr hq hn hc0x]; exact hch0
  have hchN1 : children (G2 M r L n) (c0 + 1) = [c0 + 2] := by
    rw [c2_children_same hlen hr hq hn hc1x]; exact hch1
  have hcolN : col (G2 M r L n) (c0 + 1) = bump (G2 M r L n) c0 := by
    rw [col_gexp_pre hlen (by omega) hc1x, ← bump_take (G2 M r L n) hc0x,
      gexp_take_x hlen (by omega), bump_take M hc0x]
    exact hcol
  have hk' : q - 1 = c0 + 2 := hk.symm
  let e : BumpLink M (G2 M r L n) c0 (q - 1) :=
    { j := c0 + 1
      childM := by rw [hch0]; simp
      bumpM := hcol
      lastM := by intro d hd; rw [hch0] at hd; simp at hd; omega
      kidM := by rw [hch1, hk']; simp
      kidLastM := by intro d hd; rw [hch1] at hd; simp at hd; omega
      childN := by rw [hchN0]; simp
      bumpN := hcolN
      lastN := by intro d hd; rw [hchN0] at hd; simp at hd; omega
      kidN := by rw [hchN1, hk']; simp
      kidLastN := by intro d hd; rw [hchN1] at hd; simp at hd; omega }
  -- the values at `q − 1`
  have hqm : q - 1 + 1 = q := by omega
  have hbaseM : upg M (q - 1) = some (q - 1 + 1) := by
    rw [hqm]
    exact ACpF.c1_upg_pred C.std C.ne I hlen hr hq hqr hncl
  have hbaseN : upg (G2 M r L n) (q - 1) = some (q - 1 + 1) := by
    rw [← upg_take (G2 M r L n) (show q - 1 + 1 < r + L by omega),
      gexp_take_x hlen (show 1 ≤ n by omega), upg_take M (show q - 1 + 1 < r + L by omega)]
    exact hbaseM
  have hvq := vq_eq_gexp C.std C.ne I hz h2 hlen hr hn hCN hq hqr
  have hoM : ρ.o (q - 1) = psi (ρ.v q) z z := by
    have h := chain_o_upg_next I.r0p I.z2 I.cons I.good (c := q - 1) (by omega) hbaseM
    rwa [hqm] at h
  have hoN : σ.o (q - 1) = psi (qnS M ρ r L q) z z := by
    have h := chain_o_upg_next hXN.r0p hXN.z2 hCN hGN (c := q - 1) (by omega) hbaseN
    rw [hqm, hvq] at h
    exact h
  have hvr : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hs : z < qnS M ρ r L q := lt_of_le_of_lt (z_le (ρ.v r)) hvr
  have hsa : qnS M ρ r L q < ρ.v q := qn_vqlt C.std C.ne I hlen hr hq hqr
  have ha : z < ρ.v q := lt_trans hs hsa
  have hSM : Single (ρ.o (q - 1)) := ⟨I.good.ot_o _ (by omega), _, _, hoM⟩
  have hSN : Single (σ.o (q - 1)) := ⟨hGN.ot_o _ (by omega), _, _, hoN⟩
  -- the sums over the children of `c₀ + 1`, and the bump terms of `c₀`
  have hGM : sumN ((children M (c0 + 1)).map ρ.o) = psi (ρ.v q) z z := by
    rw [hch1, ← hk', List.map_singleton, sumN_singleton hSM, hoM]
  have hGNs : sumN ((children (G2 M r L n) (c0 + 1)).map σ.o) = psi (qnS M ρ r L q) z z := by
    rw [hchN1, ← hk', List.map_singleton, sumN_singleton hSN, hoN]
  have hbtM : bumpTerm M ρ c0 (c0 + 1) = psi (ρ.v q) z z := by
    unfold bumpTerm
    rw [if_pos hcol, hGM, omega_Om_pos ha]
  have hbtN : bumpTerm (G2 M r L n) σ c0 (c0 + 1) = psi (qnS M ρ r L q) z z := by
    unfold bumpTerm
    rw [if_pos hcolN, hGNs, omega_Om_pos hs]
  have hOmM : isOT (psi (ρ.v q) z z) = true := by rw [← hoM]; exact I.good.ot_o _ (by omega)
  have hOmN : isOT (psi (qnS M ρ r L q) z z) = true := by rw [← hoN]; exact hGN.ot_o _ (by omega)
  have hone : one < psi (qnS M ρ r L q) z z := one_lt_psi_zz (ne_of_gt hs)
  have honeM : one < psi (ρ.v q) z z := one_lt_psi_zz (ne_of_gt ha)
  have hBM : sumN (one :: (children M c0).map (bumpTerm M ρ c0)) = psi (ρ.v q) z z := by
    rw [hch0, List.map_singleton, hbtM, sumN_one_cons_gt ⟨hOmM, _, _, rfl⟩ honeM,
      sumN_singleton ⟨hOmM, _, _, rfl⟩]
  have hBN : sumN (one :: (children (G2 M r L n) c0).map (bumpTerm (G2 M r L n) σ c0)) =
      psi (qnS M ρ r L q) z z := by
    rw [hchN0, List.map_singleton, hbtN, sumN_one_cons_gt ⟨hOmN, _, _, rfl⟩ hone,
      sumN_singleton ⟨hOmN, _, _, rfl⟩]
  -- `P_1(c₀) = r`
  have hend : Anc0 M c0 (q - 1) := (anc0_of_child e.childM).trans (anc0_of_child e.kidM)
  obtain ⟨_, hP1, _⟩ := c2_anchor_facts C.std C.ne I hlen hr hq hqr hncl hCL hend
  have hsle : qnS M ρ r L q ≤ ρ.v q := le_of_lt hsa
  have hside : BumpSideR2 M (G2 M r L n) ρ σ (qnS M ρ r L q) c0 (q - 1) e := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Retained _ (sumN (((children M (c0 + 1)).dropLast).map ρ.o)) _ _
      rw [hch1]
      exact retained_z _ _ _
    · show OmegaSide (sumN ((children M (c0 + 1)).map ρ.o))
        (sumN ((children (G2 M r L n) (c0 + 1)).map σ.o))
      rw [hGNs]
      exact omegaSide_Om _ _
    · show Retained _ (sumN (one :: ((children M c0).dropLast).map (bumpTerm M ρ c0)))
        (omega (sumN ((children M (c0 + 1)).map ρ.o)))
        (omega (sumN ((children (G2 M r L n) (c0 + 1)).map σ.o)))
      rw [hch0, hGM, hGNs, omega_Om_pos ha, omega_Om_pos hs]
      have h1 : sumN (one :: ([c0 + 1].dropLast).map (bumpTerm M ρ c0)) = one := by
        show sumN [one] = one
        exact sumN_singleton ⟨rfl, _, _, rfl⟩
      rw [h1]
      exact retained_Om hone hsle
    · rw [hBN]
      exact omegaSide_Om _ _
    · rw [hP1, hBM, hBN, omega_Om_pos ha, omega_Om_pos hs]
      exact retained_Om (lt_trans hvr (lt_Om_self _)) hsle
  exact ChainPathS8.bump e hside ChainPathS8.base

theorem hC2PathR8_of_R9 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR9 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR8 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  obtain ⟨pre, c0, hCL, hne, hp, hHi⟩ :=
    h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN
  refine ⟨pre, c0, hCL, hne, ?_, hHi⟩
  rcases hp with hp | hb
  · exact hp.toS8
  · exact bumpOne_path C hz h2 hlen hr hq hqr hncl hn hCN hGN hCL hb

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
    (hC2PathR9 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR9 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR9 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res60
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res59 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR8_of_R9 hC2PathR9) hInL hP hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res70
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res69 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    (AC2.hC2PathR8_of_R9 hC2PathR9) hInL hP hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.omega_Om_pos
#print axioms Ytosk.AC2.retained_Om
#print axioms Ytosk.AC2.bumpOne_path
#print axioms Ytosk.AC2.hC2PathR8_of_R9
#print axioms Ytosk.V3Main.SeedPF.translation_order_res60
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res70

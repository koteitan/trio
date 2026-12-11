/-
**Copied subtrees have the same values** (2026-12-11).

Two blocks of columns `x + t` and `y + t` (`t < s`) are copies (`SubCopy`) when they have the same columns, the
children of `x + t` and `y + t` are the same offsets inside the block, `isUpg` agrees, and `P_1` and the
upgrade target correspond (`Corr`: the same column, or the same offset inside the block).  Then `o` and `v` agree at
every offset (`subCopy_val`), by induction on a bound of the ranks `rk` (`Rk`): every dependency of `o(i)` and
`v(i)` has a smaller rank and stays inside the copy at the same offset or goes to the same column.

Measured (`probe_hiwhy.py` mode `C` of `c2-chain-path`): at all 1,087 root steps of `RootHiSame`, `d` and `c₀` have
the same number of children, the bump children at the same positions, and the subtrees of the paired bump children
are copies in this sense.  So `bumpW(d) = bumpW(c₀)` (`bumpW_eq_of_copy`), and the leaf `C2ChainPathR19` asks the
shape `RootHiCopy` in place of `RootHiBW`.  Top theorems `translation_order_res93`, `translation_surj_res103`.
-/
import Ytosk.V3C2RootBW

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfT2X G V3Main V3Main.SeedPF

/-- Two optional columns correspond: both none, the same column, or the same offset in the two blocks. -/
def Corr (x y s : Nat) : Option Nat → Option Nat → Prop
  | none, none => True
  | some i, some j => i = j ∨ ∃ t, t < s ∧ i = x + t ∧ j = y + t
  | _, _ => False

/-- The blocks `x + t` and `y + t` (`t < s`) are copies. -/
structure SubCopy (M : Mat) (x y s : Nat) : Prop where
  lenx : x + s ≤ M.length
  leny : y + s ≤ M.length
  col : ∀ t, t < s → col M (x + t) = col M (y + t)
  ch : ∀ t, t < s → ∃ L : List Nat, (∀ u ∈ L, u < s) ∧
    children M (x + t) = L.map (x + ·) ∧ children M (y + t) = L.map (y + ·)
  isUpg : ∀ t, t < s → isUpg M (x + t) = isUpg M (y + t)
  p1 : ∀ t, t < s → Corr x y s (par M 1 (x + t)) (par M 1 (y + t))
  upg : ∀ t, t < s → Corr x y s (upg M (x + t)) (upg M (y + t))

theorem entry_eq_of_col {M : Mat} {i j : Nat} (h : col M i = col M j) (k : Nat) (hk : k < 3) :
    entry M k i = entry M k j := by
  have h0 : (col M i).1 = (col M j).1 := by rw [h]
  have h1 : (col M i).2.1 = (col M j).2.1 := by rw [h]
  have h2 : (col M i).2.2 = (col M j).2.2 := by rw [h]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simpa [entry, col] using h0
  · simpa [entry, col] using h1
  · simpa [entry, col] using h2

theorem bump_eq_of_col {M : Mat} {i j : Nat} (h : col M i = col M j) : bump M i = bump M j := by
  unfold bump
  rw [entry_eq_of_col h 0 (by omega), entry_eq_of_col h 1 (by omega)]

/-- `topped` agrees on copies (the last child is at the same offset, with the same column). -/
theorem SubCopy.topped_eq {M : Mat} {x y s : Nat} (h : SubCopy M x y s) {t : Nat} (ht : t < s) :
    topped M (x + t) = topped M (y + t) := by
  obtain ⟨L, hL, hcx, hcy⟩ := h.ch t ht
  unfold topped
  rw [hcx, hcy, List.getLast?_map, List.getLast?_map]
  cases hl : L.getLast? with
  | none => rfl
  | some u =>
    have hu := hL u (List.mem_of_getLast? hl)
    simp only [Option.map_some]
    rw [h.col u hu, bump_eq_of_col (h.col t ht)]

/-- The induction hypothesis: agreement below the rank bound `K`. -/
def CopyIH (ρ : Valn) (rk : Bool → Nat → Nat) (x y s K : Nat) : Prop :=
  ∀ u, u < s → (rk true (x + u) < K → ρ.o (x + u) = ρ.o (y + u)) ∧
    (rk false (x + u) < K → ρ.v (x + u) = ρ.v (y + u))

theorem vOpt_corr {ρ : Valn} {rk : Bool → Nat → Nat} {x y s K : Nat} (ih : CopyIH ρ rk x y s K)
    {a b : Option Nat} (hc : Corr x y s a b) (hr : ∀ m, a = some m → rk false m < K) :
    vOpt ρ a = vOpt ρ b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact hc.elim
  | some i => cases b with
    | none => exact hc.elim
    | some j =>
      rcases hc with rfl | ⟨u, hu, rfl, rfl⟩
      · rfl
      · exact (ih u hu).2 (hr _ rfl)

theorem subCopy_v_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hR : Rk M rk)
    {x y s : Nat} (h : SubCopy M x y s) {t : Nat} (ht : t < s) (ih : CopyIH ρ rk x y s (rk false (x + t))) :
    ρ.v (x + t) = ρ.v (y + t) := by
  have hxM : x + t < M.length := by have := h.lenx; omega
  have hyM : y + t < M.length := by have := h.leny; omega
  have hcol := h.col t ht
  have he1 := entry_eq_of_col hcol 1 (by omega)
  have he2 := entry_eq_of_col hcol 2 (by omega)
  rw [(hC _ hxM).2, (hC _ hyM).2]
  unfold vRhs
  by_cases h1 : entry M 1 (x + t) = 0
  · have h1y : entry M 1 (y + t) = 0 := by rw [← he1]; exact h1
    rw [if_pos h1, if_pos h1y]
  have h1y : ¬ entry M 1 (y + t) = 0 := by rw [← he1]; exact h1
  rw [if_neg h1, if_neg h1y]
  have hRk := (hR (x + t) hxM).2.2 h1
  have hp := vOpt_corr ih (h.p1 t ht) hRk.1
  by_cases h2 : entry M 2 (x + t) = 0
  · have h2y : entry M 2 (y + t) = 0 := by rw [← he2]; exact h2
    rw [if_pos h2, if_pos h2y, hp]
    have hc := h.upg t ht
    have hr := hRk.2.1 h2
    congr 2
    revert hc hr
    cases upg M (x + t) <;> cases upg M (y + t) <;> intro hc hr
    · rfl
    · exact hc.elim
    · exact hc.elim
    · rename_i i j
      rcases hc with rfl | ⟨u, hu, rfl, rfl⟩
      · rfl
      · show last (ρ.v (x + u)) = last (ρ.v (y + u))
        rw [(ih u hu).2 (hr _ rfl)]
  have h2y : ¬ entry M 2 (y + t) = 0 := by rw [← he2]; exact h2
  rw [if_neg h2, if_neg h2y, hp]
  obtain ⟨L, hL, hcx, hcy⟩ := h.ch t ht
  rw [hcx, hcy, List.map_map, List.map_map]
  have hb := bump_eq_of_col hcol
  have hmap : L.map (bumpTerm M ρ (x + t) ∘ (x + ·)) = L.map (bumpTerm M ρ (y + t) ∘ (y + ·)) := by
    apply List.map_congr_left
    intro u hu
    have hus := hL u hu
    have hcu := h.col u hus
    show bumpTerm M ρ (x + t) (x + u) = bumpTerm M ρ (y + t) (y + u)
    unfold bumpTerm
    by_cases hbu : col M (x + u) = bump M (x + t)
    · have hbuy : col M (y + u) = bump M (y + t) := by rw [← hcu, ← hb]; exact hbu
      rw [if_pos hbu, if_pos hbuy]
      obtain ⟨L', hL', hcx', hcy'⟩ := h.ch u hus
      rw [hcx', hcy', List.map_map, List.map_map]
      have hm' : L'.map (ρ.o ∘ (x + ·)) = L'.map (ρ.o ∘ (y + ·)) := by
        apply List.map_congr_left
        intro w hw
        have hmemu : x + u ∈ children M (x + t) := by rw [hcx]; exact List.mem_map_of_mem hu
        have hmemw : x + w ∈ children M (x + u) := by rw [hcx']; exact List.mem_map_of_mem hw
        exact (ih w (hL' w hw)).1 (hRk.2.2 h2 _ hmemu hbu _ hmemw)
      rw [hm']
    · have hbuy : ¬ col M (y + u) = bump M (y + t) := by rw [← hcu, ← hb]; exact hbu
      rw [if_neg hbu, if_neg hbuy]
  rw [hmap]

theorem subCopy_o_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hR : Rk M rk)
    {x y s : Nat} (h : SubCopy M x y s) {t : Nat} (ht : t < s) (ih : CopyIH ρ rk x y s (rk true (x + t))) :
    ρ.o (x + t) = ρ.o (y + t) := by
  have hxM : x + t < M.length := by have := h.lenx; omega
  have hyM : y + t < M.length := by have := h.leny; omega
  have hcol := h.col t ht
  have hv : ρ.v (x + t) = ρ.v (y + t) := (ih t ht).2 (hR (x + t) hxM).1
  rw [(hC _ hxM).1, (hC _ hyM).1]
  unfold oRhs
  obtain ⟨L, hL, hcx, hcy⟩ := h.ch t ht
  rw [hv, hcx, hcy, List.map_map, List.map_map]
  have hb := bump_eq_of_col hcol
  have hmap : L.map (cnt M ρ (x + t) ∘ (x + ·)) = L.map (cnt M ρ (y + t) ∘ (y + ·)) := by
    apply List.map_congr_left
    intro u hu
    have hus := hL u hu
    have hcu := h.col u hus
    show cnt M ρ (x + t) (x + u) = cnt M ρ (y + t) (y + u)
    unfold cnt
    by_cases hbu : col M (x + u) = bump M (x + t)
    · have hbuy : col M (y + u) = bump M (y + t) := by rw [← hcu, ← hb]; exact hbu
      rw [if_pos hbu, if_pos hbuy]
    have hbuy : ¬ col M (y + u) = bump M (y + t) := by rw [← hcu, ← hb]; exact hbu
    rw [if_neg hbu, if_neg hbuy]
    have hiu := h.isUpg u hus
    have htp := h.topped_eq hus
    by_cases hut : isUpg M (x + u) = true ∧ topped M (x + u) = true
    · have huty : isUpg M (y + u) = true ∧ topped M (y + u) = true := by rw [← hiu, ← htp]; exact hut
      rw [if_pos hut, if_pos huty]
    have huty : ¬ (isUpg M (y + u) = true ∧ topped M (y + u) = true) := by rw [← hiu, ← htp]; exact hut
    rw [if_neg hut, if_neg huty]
    have hmemu : x + u ∈ children M (x + t) := by rw [hcx]; exact List.mem_map_of_mem hu
    exact (ih u hus).1 ((hR (x + t) hxM).2.1 _ hmemu hbu hut)
  rw [hmap]

/-- **Copied subtrees have the same values.** -/
theorem subCopy_val {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hR : Rk M rk)
    {x y s : Nat} (h : SubCopy M x y s) :
    ∀ t, t < s → ρ.o (x + t) = ρ.o (y + t) ∧ ρ.v (x + t) = ρ.v (y + t) := by
  have key : ∀ N, CopyIH ρ rk x y s N := by
    intro N
    induction N with
    | zero => intro u _; exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ihN =>
      have mono : ∀ K, K ≤ N → CopyIH ρ rk x y s K := fun K hK u hu =>
        ⟨fun hl => (ihN u hu).1 (by omega), fun hl => (ihN u hu).2 (by omega)⟩
      intro u hu
      exact ⟨fun hl => subCopy_o_step hC hR h hu (mono _ (by omega)),
        fun hl => subCopy_v_step hC hR h hu (mono _ (by omega))⟩
  intro t ht
  exact ⟨(key _ t ht).1 (Nat.lt_succ_self _), (key _ t ht).2 (Nat.lt_succ_self _)⟩

theorem map_eq_of_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ a b, R a b → f a = g b) : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → l.map f = l'.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [List.map_cons, List.map_cons, hfg _ _ h, map_eq_of_forall₂ hfg t]

/-- Children at the same position of `d` and `c`: both bump children or neither, and copied subtrees if bump. -/
def BumpPairCopy (M : Mat) (d c a a' : Nat) : Prop :=
  (col M a = bump M d ↔ col M a' = bump M c) ∧ (col M a = bump M d → ∃ s, SubCopy M a a' (s + 1))

/-- **The same bump sum from copied bump subtrees.** -/
theorem bumpW_eq_of_copy {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hR : Rk M rk)
    {d c : Nat} (hF : List.Forall₂ (BumpPairCopy M d c) (children M d) (children M c)) :
    bumpW M ρ d = bumpW M ρ c := by
  unfold bumpW
  have hmap : (children M d).map (bumpTerm M ρ d) = (children M c).map (bumpTerm M ρ c) := by
    apply map_eq_of_forall₂ _ hF
    intro a a' hR'
    unfold bumpTerm
    by_cases hba : col M a = bump M d
    · rw [if_pos hba, if_pos (hR'.1.mp hba)]
      obtain ⟨s, hs⟩ := hR'.2 hba
      obtain ⟨L, hL, hcx, hcy⟩ := hs.ch 0 (by omega)
      rw [Nat.add_zero] at hcx hcy
      rw [hcx, hcy, List.map_map, List.map_map]
      have hm : L.map (ρ.o ∘ (a + ·)) = L.map (ρ.o ∘ (a' + ·)) := by
        apply List.map_congr_left
        intro u hu
        exact (subCopy_val hC hR hs u (hL u hu)).1
      rw [hm]
    · have hba' : ¬ col M a' = bump M c := fun h' => hba (hR'.1.mpr h')
      rw [if_neg hba, if_neg hba']
  rw [hmap]

/-- The fact at the step of `r` for `c₀`, as a shape: the same column, row 2 nonzero, copied bump subtrees. -/
def RootHiCopy (M : Mat) (ρ : Valn) (pre : List Nat) (c0 : Nat) : Prop :=
  CL M c0 ≠ [] → ∀ pre' d, pre = pre' ++ [d] → ∀ P t, argT M ρ c0 = app P t → Single t →
    psi (succ (ρ.v c0)) z z ≤ t → col M d = col M c0 ∧ entry M 2 c0 ≠ 0 ∧
      List.Forall₂ (BumpPairCopy M d c0) (children M d) (children M c0)

theorem rootHiBW_of_copy {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hR : Rk M rk)
    {pre : List Nat} {c0 : Nat} (h : RootHiCopy M ρ pre c0) : RootHiBW M ρ pre c0 := by
  intro hnil pre' d hpre P t hy ht hhi
  obtain ⟨hcol, h2, hF⟩ := h hnil pre' d hpre P t hy ht hhi
  exact ⟨hcol, h2, bumpW_eq_of_copy hC hR hF⟩

/-- **The leaf with copied bump subtrees:** `C2ChainPathR18` with `RootHiCopy`. -/
def C2ChainPathR19 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC12 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) r c0 (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiCopy M ρ pre c0)

theorem hC2PathR18_of_R19 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR19 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR18 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I := coreW C.S C.I
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with htop | h'
  · exact Or.inl htop
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h' n hn σ hCN hGN
    exact ⟨pre, c0, hCL, hne, hp, rootHiBW_of_copy I.cons I.rank hroot⟩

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
    (hC2PathR19 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR19 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ9 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ9 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR19 hInL hChZ9 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C2ChainPathR19`** (2026-12-11): `RootHiSame` from the shape of copied bump subtrees
(`hC2PathR18_of_R19`, `subCopy_val`). -/
theorem translation_order_res93
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res92 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR18_of_R19 hC2PathR19) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res103
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res102 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR18_of_R19 hC2PathR19) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.subCopy_val
#print axioms Ytosk.AC2.bumpW_eq_of_copy
#print axioms Ytosk.AC2.hC2PathR18_of_R19
#print axioms Ytosk.V3Main.SeedPF.translation_order_res93
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res103

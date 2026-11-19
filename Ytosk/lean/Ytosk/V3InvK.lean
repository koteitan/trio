import Ytosk.V3InvJ
import Ytosk.V3C1KeepBot2

namespace Ytosk
open T Classical

def RowK (M : Mat) : Prop :=
  ∀ c p, par M 0 c = some p → entry M 1 c = entry M 1 p → entry M 2 c ≤ entry M 2 p

theorem rowK_take {M : Mat} (h : RowK M) (k : Nat) : RowK (M.take k) := by
  intro c p hp h1
  by_cases hc : c < k
  · have hpc := par_lt _ 0 c p hp
    rw [par_take M 0 c hc] at hp
    rw [entry_take M 1 hc, entry_take M 1 (by omega)] at h1
    rw [entry_take M 2 hc, entry_take M 2 (by omega)]
    exact h c p hp h1
  · have hout := par0_out (M := M.take k) (c := c) (p := p) (by simp only [List.length_take]; omega)
    exact False.elim (hout hp)

section
variable {S : Mat} {r L d0 d1 n : Nat} (hS : Seed S r L d0 d1)
include hS

theorem Seed.rowK (hK : RowK S) (hJ : RowJ S)
    (hGr : 0 < d1 → ∀ q, 0 < q → q < L → par S 0 (r + q) = some r → TRIO.le1 S r (r + q))
    (hn : 1 ≤ n) : RowK (TRIO.gexp S r L d0 d1 n) := by
  have hlS := hS.len
  have hL := hS.pos
  intro d p hp heq
  have hdN : d < (TRIO.gexp S r L d0 d1 n).length := by
    by_contra h
    exact par0_out (by omega) hp
  rcases hS.parN hn hdN hp with ⟨hdl, hpS⟩ | ⟨c, q, P, hc1, hc, hq0, hq, rfl, hP, hrP, rfl⟩ |
      ⟨c, P, hc1, hc, rfl, hAs, hg, hP, hrP, rfl⟩ | ⟨c, hc1, hc, rfl, hd0, hd1, hpS⟩
  · have hpl := par_lt S 0 d p hpS
    rw [hS.eN_pre hn 1 hdl, hS.eN_pre hn 1 (by omega)] at heq
    rw [hS.eN_pre hn 2 hdl, hS.eN_pre hn 2 (by omega)]
    exact hK d p hpS heq
  · have hPq := par_lt S 0 _ _ hP
    have hrP' := hrP.le
    rw [e1N_blk hS.len hc hq, hS.e1N_sh hc hrP' (by omega)] at heq
    rw [e2N_blk hS.len hc hq, hS.e2N_sh hc hrP' (by omega)]
    by_cases hsame : entry S 1 (r + q) = entry S 1 P
    · exact hK _ _ hP hsame
    by_cases hz : entry S 2 (r + q) = 0
    · omega
    have hj := hJ (r + q) P hz hP
    rcases Nat.eq_zero_or_pos d1 with hd1 | hd1
    · subst hd1; simp only [Nat.mul_zero, ite_self, Nat.add_zero] at heq; contradiction
    by_cases hgq : TRIO.le1 S r (r + q)
    · rw [if_pos hgq] at heq
      split_ifs at heq <;> omega
    · rw [if_neg hgq] at heq
      by_cases hgP : TRIO.le1 S r P
      · exfalso
        by_cases hPr : P = r
        · subst hPr; exact hgq (hGr hd1 q hq0 hq hP)
        · exact hgq (guard_eq hrP hP (by omega) hgP hPr hj)
      · rw [if_neg hgP] at heq; contradiction
  · have hPs := par_lt S 0 _ _ hP
    have hrP' := hrP.le
    rw [hS.e1N_root hc1 hc, hS.e1N_sh (by omega) hrP' (by omega)] at heq
    rw [hS.e2N_root hc, hS.e2N_sh (by omega) hrP' (by omega)]
    by_cases hz : entry S 2 (r + L) = 0
    · omega
    have hj := hJ (r + L) P hz hP
    have hsame : entry S 1 (r + L) = entry S 1 P := by split_ifs at heq <;> omega
    exact hK _ _ hP hsame
  · subst hd0 hd1
    have hpr := par_lt S 0 _ _ hpS
    rw [hS.e1N_root hc1 hc, hS.eN_pre hn 1 (by omega), hS.e1s] at heq
    rw [hS.e2N_root hc, hS.e2s, hS.eN_pre hn 2 (by omega)]
    apply hK r p hpS
    simpa using heq
end

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
include hx

theorem rowK_seed {r d0 d1 : Nat} (hK : RowK M) (hrx : r < x)
    (hcase : entry M 2 r = 0 ∨ (d0 = 0 ∧ d1 = 0 ∧ par (seedOf M r d0 d1) 0 x = par M 0 r)) :
    RowK (seedOf M r d0 d1) := by
  intro c p hp heq
  have hcx : c ≤ x := by
    by_contra h
    exact par0_out (by rw [seed_len hx]; omega) hp
  have hpc := par_lt _ 0 c p hp
  rcases Nat.lt_or_ge c x with h | h
  · rw [seed_par_lt hx 0 h] at hp
    rw [seed_entry_lt hx 1 h, seed_entry_lt hx 1 (by omega)] at heq
    rw [seed_entry_lt hx 2 h, seed_entry_lt hx 2 (by omega)]
    exact hK c p hp heq
  · have hce : c = x := by omega
    subst hce
    rw [seed_e2x hx, seed_entry_lt hx 2 (by omega)]
    rcases hcase with h0 | ⟨rfl, rfl, hpx⟩
    · omega
    · rw [hpx] at hp
      rw [seed_e1x hx, seed_entry_lt hx 1 (by omega)] at heq
      exact hK r p hp (by simpa using heq)
end

theorem rowK_of_seed {M : Mat} {r d0 d1 x n : Nat} (hx : x + 1 = M.length) (hrx : r < x)
    (hS : Seed (seedOf M r d0 d1) r (x - r) d0 d1) (hK : RowK (seedOf M r d0 d1)) (hJ : RowJ (seedOf M r d0 d1))
    (hGr : 0 < d1 → ∀ q, 0 < q → q < x - r → par (seedOf M r d0 d1) 0 (r + q) = some r →
      TRIO.le1 (seedOf M r d0 d1) r (r + q))
    (hn : 1 ≤ n) : RowK (TRIO.gexp M r (x - r) d0 d1 n) := by
  have hc : TRIO.gexp (seedOf M r d0 d1) r (x - r) d0 d1 n = TRIO.gexp M r (x - r) d0 d1 n :=
    gexp_congr (by rw [seed_len hx]; omega) (by omega) (fun j hj => seed_getD_lt hx (by omega))
  rw [← hc]
  exact hS.rowK hK hJ hGr hn

/-- RowK survives expansion together with RowJ and the structural invariants. -/
theorem rowK_expand' {M : Mat} (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M)
    (hK : RowK M) (hJ : RowJ M) (n : Nat) : RowK (expand M n) := by
  by_cases hM : M.length < 2
  · rw [expand_short hM]; simpa using rowK_take hK 0
  rcases expand_cases M n (by omega) with he | ⟨r, hp, he⟩
  · rw [he]; exact rowK_take hK _
  rw [he]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [gexp_n0]; exact rowK_take hK r
  have hx : (M.length - 1) + 1 = M.length := by omega
  have hxM : M.length - 1 < M.length := by omega
  unfold TRIO.srow at hp ⊢
  by_cases h2 : 0 < TRIO.entry M 2 (M.length - 1)
  · simp only [h2, if_true] at hp ⊢
    have hrx := par_lt M 2 _ r hp
    obtain ⟨_, _, _, he2, hle, _⟩ := (par2_iff M hxM).mp hp
    have hA := anc0_of_par M 2 r _ hp
    have hx2 := hZ2 (M.length - 1)
    have he2' : entry M 2 r < entry M 2 (M.length - 1) := he2
    have h0lt := anc0_e0_lt hA (by omega)
    have h1lt : entry M 1 r < entry M 1 (M.length - 1) :=
      (le1_window hxM hA).mp hle _ hA (Anc0.refl _) (by omega)
    have he0 : entry M 0 r + (entry M 0 (M.length - 1) - entry M 0 r) = entry M 0 (M.length - 1) := by
      omega
    have he1 : entry M 1 r + (entry M 1 (M.length - 1) - entry M 1 r) = entry M 1 (M.length - 1) := by
      omega
    have hS := seed_seed_ge1 (d1 := entry M 1 (M.length - 1) - entry M 1 r) hx hrx hA he0 (fun _ =>
      TRIO.le1_of_agree_last (by rw [seed_len hx]; omega) hxM (fun j hj => seed_getD_lt hx hj)
        (by rw [seed_getD_x hx]; simp only; rw [← entry0_getD]; exact he0)
        (by rw [seed_getD_x hx]; simp only; rw [← entry1_getD]; exact he1) hle)
    have h1 := par1_of_par2 hZ2 hZ1 hxM hp
    exact rowK_of_seed hx hrx hS (rowK_seed hx hK hrx (Or.inl (by omega))) (rowJ_seed hx hJ hrx (Or.inl (by omega)))
      (fun _ q _ hq hpq => seed_child_guard hx hR0 hSD h1 (by omega) hpq) hn
  · simp only [h2, if_false] at hp ⊢
    by_cases h1x : 0 < TRIO.entry M 1 (M.length - 1)
    · simp only [h1x, if_true] at hp ⊢
      have hrx := par_lt M 1 _ r hp
      have hA := anc0_of_par M 1 r _ hp
      have h0lt := anc0_e0_lt hA (by omega)
      have he0 : entry M 0 r + (entry M 0 (M.length - 1) - entry M 0 r) =
          entry M 0 (M.length - 1) := by omega
      have hS := seed_seed_ge1 (d1 := 0) hx hrx hA he0 (fun h => absurd h (by omega))
      have hr2 : entry M 2 r = 0 := e2_r_zero hp hA (by omega) hZ2 hZ1
      exact rowK_of_seed hx hrx hS (rowK_seed hx hK hrx (Or.inl hr2)) (rowJ_seed hx hJ hrx (Or.inl hr2))
        (fun h => absurd h (Nat.lt_irrefl 0)) hn
    · simp only [h1x, if_false] at hp ⊢
      have hrx := par_lt M 0 _ r hp
      have hS := seed_seed0 hx hp
      exact rowK_of_seed hx hrx hS (rowK_seed hx hK hrx (Or.inr ⟨rfl, rfl, seed_par_x0 hx hp⟩)) (rowJ_seed hx hJ hrx (Or.inr ⟨rfl, rfl, seed_par_x0 hx hp⟩))
        (fun h => absurd h (Nat.lt_irrefl 0)) hn

theorem rowK_expand {M : Mat} (h : SInvX M) (hK : RowK M) (hJ : RowJ M) (n : Nat) : RowK (expand M n) :=
  rowK_expand' h.r0p h.z2 h.loc.1 h.loc.2.1 hK hJ n

theorem sro_rowK : RowK SRO := by
  have := par0_of_lt (M := SRO) (P := fun c p => entry SRO 1 c = entry SRO 1 p → entry SRO 2 c ≤ entry SRO 2 p)
    (by decide)
  exact fun c p hp he => this c p hp he

theorem rowK_std {M : Mat} (h : Std M) : RowK M := by
  induction h with
  | sro => exact sro_rowK
  | @exp M n hM ih =>
    rcases sInvX_std' hM with h | h
    · subst h
      obtain ⟨hR0, _, hZ2, _⟩ := sro_cols
      exact rowK_expand' hR0 hZ2 sro_sibDec sro_z1c ih (rowJ_std hM) n
    · exact rowK_expand h ih (rowJ_std hM) n

end Ytosk

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

private theorem path_row2 {N : Mat} (hR0 : R0P N) (hZ2 : Z2 N) (hK : RowK N) (hJ : RowJ N)
    {r c k : Nat} (hk : k < N.length) (hpc : par N 0 c = some r)
    (hp1k : par N 1 k = some r) (h1c : entry N 1 c = entry N 1 k)
    (he : EndAt N c k) (htop : topped N c = false) :
    ∀ a, Anc0 N c a → Anc0 N a k → a ≠ c → par N 1 a = some r → entry N 2 a ≠ 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hca hak hac hp1a h2a
    have hal : a < N.length := by have := hak.le; omega
    have hrc := par_lt N 0 c r hpc
    have h1ak : entry N 1 a = entry N 1 k := by
      have hlow := par1_between hp1k a hak (by have := hca.le; omega)
      have hhi := par1_between hp1a c hca hrc
      omega
    obtain ⟨b, hpb, hcb⟩ : ∃ b, par N 0 a = some b ∧ Anc0 N c b := by
      cases hca with
      | refl => exact False.elim (hac rfl)
      | step hp hA => exact ⟨_, hp, hA⟩
    have hbl := par_lt N 0 a b hpb
    have hba := anc0_of_par N 0 b a hpb
    have hbk := hba.trans hak
    have h1b : entry N 1 b = entry N 1 a := by
      have hlow := par1_between hp1k b hbk (by have := hcb.le; omega)
      have hhi := hJ a b (by omega) hpb
      omega
    have h2b : entry N 2 b = 1 := by
      have hle := hK a b hpb (by omega)
      have := hZ2 b
      omega
    by_cases hbc : b = c
    · subst b
      have ha : a ∈ children N c := mem_children_iff.mpr ⟨hal, hpb⟩
      have hmax : ∀ d ∈ children N c, d ≤ a := by
        intro d hd
        by_contra hn
        have hdk := c1_desc_le_end he (anc0_of_child hd)
        exact not_anc_sib ha hd (by omega) (anc_between hak d (by omega) hdk)
      obtain ⟨pre, hpre⟩ := c1_last_list (children_sorted N c) ha hmax
      have hbb : col N a = bump N c := by
        rw [entry_col N a, hR0 a c hpb, ← h1b, h2a]
        rfl
      have hget : (children N c).getLast? = some a := by
        rw [hpre, List.getLast?_append]; simp
      have ht : topped N c = true := by unfold topped; rw [hget]; simpa using hbb
      rw [htop] at ht; cases ht
    · have hp1b : par N 1 b = some r := by
        rw [par1_some_iff]
        refine ⟨mem_ancL_of_anc ((anc0_of_par N 0 r c hpc).trans hcb) (by have := hcb.le; omega), ?_, ?_⟩
        · have := par1_entry_lt hp1a; omega
        · intro w hw hrw
          have hwb := anc0_of_mem_ancL hw
          have hwa := hwb.trans hba
          have hbet := par1_between hp1a w hwa hrw
          omega
      exact ih b hbl hcb hbk hbc hp1b h2b

theorem c1Path3_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (hK : RowK M) (hJ : RowJ M)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {Lc : List Nat} {c0 : Nat} (hCL : CL (M.take (r + L)) r = Lc ++ [c0])
    (htop : topped (M.take (r + L)) c0 = false) (hend : Anc0 (M.take (r + L)) c0 (q - 1)) :
    ∀ a, Anc0 (M.take (r + L)) c0 a → Anc0 (M.take (r + L)) a (q - 1) → a ≠ c0 →
      par (M.take (r + L)) 1 a = some r → entry (M.take (r + L)) 2 a ≠ 1 := by
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  have hcM : c0 ∈ children M r := by rw [children_take] at hcT; exact (List.mem_filter.mp hcT).1
  have hpc0 := (mem_children_iff.mp hcM).2
  have hcx : c0 < r + L := by have := hend.le; omega
  obtain ⟨hpq, hnq, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  have hcq : c0 < q := by have := hend.le; have := (mem_children hcM).1; omega
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  obtain ⟨m, hp1k, hp1q, hcolq, _⟩ := upg_spec hup
  have hmr : m = r := by
    apply anc0_eq_of_e0 (anc0_of_par M 1 m q hp1q) (anc0_of_child hqM)
    have h0 := e0_of_col hcolq
    have h0r := I.r0p q r hpq
    omega
  subst m
  have hcAk : Anc0 M c0 (q - 1) := anc0_of_take hend
  have h1lo := (sInvXJ_std hM hS).1.r1s c0 r hpc0
  have h1hi := par1_between hp1k c0 hcAk (mem_children hcM).1
  have h1k := par1_entry_lt hp1k
  have h1c : entry M 1 c0 = entry M 1 (q - 1) := by omega
  have hp1kT : par (M.take (r + L)) 1 (q - 1) = some r := by rw [par_take M 1 (q - 1) hkx]; exact hp1k
  have h1cT : entry (M.take (r + L)) 1 c0 = entry (M.take (r + L)) 1 (q - 1) := by
    rw [entry_take M 1 hcx, entry_take M 1 hkx]; exact h1c
  have hqT : q ∈ children (M.take (r + L)) r := by
    rw [children_take]; exact List.mem_filter.mpr ⟨hqM, by simpa using hqx⟩
  have he : EndAt (M.take (r + L)) c0 (q - 1) := by
    refine ⟨hend.le, fun t hct htk => anc_between hend t hct htk, ?_⟩
    rw [show q - 1 + 1 = q by have := (mem_children hqM).1; omega]
    exact not_anc_sib hcT hqT (by omega)
  exact path_row2 (R0P_take I.r0p _) (Z2_take I.z2 _) (rowK_take hK _) (rowJ_take hJ _)
    hkT (mem_children_iff.mp hcT).2 hp1kT h1cT he htop

theorem c1UntopPath2_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (hP : C1UntopPath M) : C1UntopPath2 M := by
  intro r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  obtain ⟨he, hc⟩ := hP r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  exact ⟨he, hc, c1Path3_of hM hS I (rowK_std hM) (rowJ_std hM) hlen hr hq hqr hncl hCL htop he⟩

end Ytosk.ACpF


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
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res47
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res46 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1UntopPath2_of C.std C.ne (coreW C.S C.I) (hP M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res57
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res56 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1UntopPath2_of C.std C.ne (coreW C.S C.I) (hP M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.rowK_std
#print axioms Ytosk.ACpF.c1Path3_of
#print axioms Ytosk.ACpF.c1UntopPath2_of
#print axioms Ytosk.V3Main.SeedPF.translation_order_res47
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res57

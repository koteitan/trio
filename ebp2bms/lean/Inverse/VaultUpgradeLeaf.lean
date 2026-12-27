import Inverse.VaultThirdSetup

/-! # Both bounds at the upgraded leaf. Adapted from ALbU.upgARes_of_ot. -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Upgrade
open T LB ALbE
open V3Main.SeedPF (SVRel)
variable (h : Case M r L)
  (hp : par M 0 (r+L) = some r) (hu : upg M (r+L-1) = some (r+L))
  (I : Thin.Basic M ρ rk) (C : Thin.Context M ρ rk)
include h hp hu I

local notation "V₀" => ρ.v r

theorem leaf : ∀ k m, k ≤ m + 1 →
    RO (natT k) (ρ.o (r + L - 1)) (psi (addN V₀ (m + 1)) z z) := by
  have hlen := h.len
  have hq := hp
  have hr := h.par
  have hux := hu
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hVo : isOT V₀ = true := I.good.ot_v r hrM
  have hV'o : isOT (succ V₀) = true := isOT_succ hVo
  have hVV : V₀ < succ V₀ := lt_succ_self _
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (show r + L < M.length by omega) hr
  obtain ⟨hp1x, he1l, he2l⟩ := Thin.Proved.Ytosk.V3Main.SeedPF.sv_last_facts I hlen hr hux
  have hxl : r + L - 1 < M.length := by omega
  -- the old values at `x − 1`
  have hvx : ρ.v (r + L - 1) = add V₀ (psi z one z) := by
    rw [(I.cons _ hxl).2]
    unfold vRhs
    rw [if_neg he1l, if_pos he2l, hux, hp1x]
    show sf (add (ρ.v r) (last (ρ.v (r + L)))) = _
    have hvxx := Thin.Proved.Ytosk.v_x_qr I hlen hr
    rw [hvxx, last_add_single, sf_ot]
    rw [← hvxx]; exact I.good.ot_v (r + L) (by omega)
  have hox : ρ.o (r + L - 1) = psi (ρ.v (r + L - 1)) z z := by
    rw [(I.cons _ hxl).1, WfQrL10.oRhs_sub (fun d hd => by
      exfalso
      have hd1 := (mem_children hd).1
      have hd2 := (mem_children hd).2
      have hde : d = r + L := by omega
      have hpd := (mem_children_iff.mp hd).2
      rw [hde, hq] at hpd
      have := Option.some.inj hpd
      omega), sf_ot (WfQrL10.isOT_om (I.good.ot_v _ hxl))]
  have hvxne : ρ.v (r + L - 1) ≠ z := by
    rw [hvx]; intro h0
    have := last_add_single (s := z) (y := one) V₀
    rw [h0] at this; simp [last] at this
  have hvxs : isSucc (ρ.v (r + L - 1)) = false := by
    rw [hvx]; unfold isSucc; rw [last_add_single]; rfl
  have hOTaddN : ∀ j, isOT (addN V₀ (j + 1)) = true := by
    intro j
    induction j with
    | zero => exact hV'o
    | succ j ih =>
      rw [← shf_addN hVo (show 1 ≤ j + 1 by omega)]
      exact isOT_shf hVo hV'o hVV ih
  -- the sandwich at the base
  intro k m hkm
  have hfs : fsD (ρ.o (r + L - 1)) (natT k) = psi (fsD (ρ.v (r + L - 1)) (natT k)) z z := by
    rw [hox]; exact fsD_sub hvxne hvxs
  have hle : fsD (ρ.v (r + L - 1)) (natT k) ≤ addN V₀ k := by
    rw [hvx]; exact ALbC.fsD_add_w_le V₀ k
  refine ⟨ρ.v (r + L - 1), z, addN V₀ (m + 1), z, hox, rfl, I.good.ot_o _ hxl,
    WfQrL10.isOT_om (hOTaddN m), rfl, ?_, ?_, ?_, ?_⟩
  · rw [hox]; intro h1; unfold one at h1; exact hvxne (T.psi.inj h1).1
  · rw [hfs]; exact le_psi_sub (le_trans hle (addN_le hkm))
  · rw [hox, hvx]; exact le_psi_sub (le_of_lt (app_natT_lt_add_w V₀ (m + 1)))
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · right
      rw [hfs, psi_lt_psi_z_iff]
      left
      rw [hk0] at hle ⊢
      have h0 : addN V₀ 0 = V₀ := by unfold addN; exact app_z_right V₀
      rw [h0] at hle
      exact lt_of_le_of_lt hle (lt_addN (by omega))
    · left
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp [natT]

#print axioms leaf
end Upgrade
end Ytosk.Inverse.ThirdRow

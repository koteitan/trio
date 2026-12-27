import Inverse.VaultThirdFixed
import Ytosk.V3ExpT2CR
import Ytosk.V3ValT1R

/-! # Each third-row copy updates a single ordinal by one fixed substitution -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


def ValidAt (M : Mat) (ρ : Valn) (i : Nat) : Prop :=
  isOT (ρ.o i) = true ∧ isOT (ρ.v i) = true ∧ (cvals M ρ i).Pairwise (fun a b => b ≤ a)

def transport (M : Mat) (r p : Nat) (x : T) :=
  let ρ := valuation (expand M 2)
  shO (ρ.v r) (ρ.v p) x

namespace Case
variable (h : Case M r L)
include h

theorem grow (hn : 2 ≤ n) (hg : Good3 (expand M n) (valuation (expand M n))) :
    isOT ((valuation (expand M (n+1))).v (r+L)) = true ∧
      (valuation (expand M n)).v r < (valuation (expand M (n+1))).v (r+L) := by
  have hs := h.standard_step n
  have hl := (h.cut hn).size
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have hp := h.parent hn
  rw [(h.common (by omega : 2 ≤ n+1)).1,← (h.common hn).1]
  exact ⟨hg.ot_v _ hl,v_par1_lt (consistent hs.1 hs.2) hg hr _ _ _ le_rfl hl
    (by have := par1_entry_lt hp;omega) hp⟩

theorem copied (hn : 2 ≤ n) (hg : Good3 (expand M n) (valuation (expand M n))) :
    (valuation (expand M (n+1))).o (r+L) =
      transport M r (r+L) ((valuation (expand M n)).o r) ∧
    ∀ i, r+L ≤ i → i < (expand M (n+1)).length →
      ValidAt (expand M (n+1)) (valuation (expand M (n+1))) i := by
  obtain ⟨d,e,hd,he,hd₀,he₀⟩ := h.delta
  have hx : TRIO.le1 M r (r+L) := by
    obtain ⟨_,_,_,_,hl,_⟩ := (par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par
    exact hl
  have hN := h.standard_step (n+1)
  have hP := h.standard_step n
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  obtain ⟨rkN,hRN⟩ := rk_std hN.1 hN.2
  obtain ⟨rkP,hRP⟩ := rk_std hP.1 hP.2
  have hXN := (sInvXJ_std hN.1 hN.2).1.toSInv
  obtain ⟨hXP,hJ⟩ := sInvXJ_std hP.1 hP.2
  have hX := (sInvXJ_std h.std.1 h.std.2).1
  have h₂ := h.heights.1
  have h₃ : 2 ≤ n+1 := by omega
  have hV := h.grow hn hg
  unfold transport
  dsimp only
  rw [← (h.common hn).2,← (h.common h₃).1]
  rw [h.step hd₀ he₀ (n+1),h.step hd₀ he₀ n] at *
  have hB := t2Base_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hX.loc.2.2.2 h.inv.uat
    hXN.uat hXP.toSInv.uat (consistent h.std.1 h.std.2) hCN hRN hCP hRP
  have hK := t2GuardKids_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hXP.toSInv.bumpE2
  have hR := t2RootKids_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ h.inv.r0p h.inv.sibDec
  have hl : (TRIO.gexp M r L d e n).length = r+n*L := TRIO.gexp_length h.len
  have hKV : T2GuardVal (TRIO.gexp M r L d e n) (valuation (TRIO.gexp M r L d e n)) r := by
    apply t2GuardVal_of hXP hJ hCP hg
      (by rw [entry_gexp_pre h.len (by omega) 2 (by have := h.pos;omega)];exact h₂)
    intro c hc hl'
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hc
    exact ancP_r h.len h.pos h.anc hd₀ h₃ hd he hx (by simpa using (show a < n*L by omega))
  have hh := copy_good3_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hXP.toSInv.bumpE2
    hCN hCP hg hRP hK hKV hR hB hV.1 hV.2
  simp only [Nat.add_sub_cancel] at hh
  have hm := Nat.mul_pos (by omega : 0 < n) h.pos
  constructor
  · exact ((hh 0 (by omega)).1 (TRIO.le1_refl (by omega))).2
  intro i hi hi'
  rw [TRIO.gexp_length h.len,Nat.succ_mul] at hi'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (hh a (by omega)).2.2

#print axioms copied
end Case
end Ytosk.Inverse.ThirdRow

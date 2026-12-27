import Inverse.VaultRegularOld

/-! # The first new block at the third row -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open ThirdRow
variable (good : Terms)
include good

theorem copy2 (h : ThirdRow.Case M r L) (hm : Good3 M (valuation M)) :
    ∀ i, r+L ≤ i → i < (expand M 2).length → Dec (expand M 2) i := by
  obtain ⟨q,hp⟩ := h.prev
  obtain ⟨d,e,hd,he,hd₀,he₀⟩ := h.delta
  have hx : TRIO.le1 M r (r+L) := by
    obtain ⟨_,_,_,_,hl,_⟩ := (par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par
    exact hl
  have hN := h.standard_step 2
  have hP := h.standard_step 1
  have hCN := consistent hN.1 hN.2
  have hCP := consistent hP.1 hP.2
  obtain ⟨rkN,hRN⟩ := rk_std hN.1 hN.2
  obtain ⟨rkP,hRP⟩ := rk_std hP.1 hP.2
  have hXN := (sInvXJ_std hN.1 hN.2).1.toSInv
  obtain ⟨hXP,hJ⟩ := sInvXJ_std hP.1 hP.2
  have hX := (sInvXJ_std h.std.1 h.std.2).1
  have h₂ := h.heights.1
  have h₃ : 2 ≤ 2 := by decide
  have H : OrderProof.Scene M (expand M 2) r L q 2 := ⟨h,hp,by decide,rfl⟩
  have hg : Good3 (expand M 1) (valuation (expand M 1)) := by
    rw [h.one_step];exact (Truncation.erase h.std h.len hm (good _ (Sibling.take h.std)).ot_o).1
  have gn := good _ hN
  have hV : (valuation (expand M 1)).v r < (valuation (expand M 2)).v (r+L) := by
    have hu := ((Truncation.erase h.std h.len hm (good _ (Sibling.take h.std)).ot_o).2 r
      (by have := h.pos;omega)).2
    rw [h.one_step]
    have he := h.parent (by decide : 2 ≤ 2)
    have hh := higher hCN gn hRN _ _ r le_rfl H.size (by have := par1_entry_lt he;omega) he
    rw [H.root] at hh
    exact hu.trans_lt hh
  have ht := gn.ot_v _ H.size
  rw [h.step hd₀ he₀ 2,h.step hd₀ he₀ 1] at *
  have hB := t2Base_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hX.loc.2.2.2 h.inv.uat
    hXN.uat hXP.toSInv.uat (consistent h.std.1 h.std.2) hCN hRN hCP hRP
  have hK := t2GuardKids_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hXP.toSInv.bumpE2
  have hR := t2RootKids_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ h.inv.r0p h.inv.sibDec
  have hl : (TRIO.gexp M r L d e 1).length = r+1*L := TRIO.gexp_length h.len
  have hKV : T2GuardVal (TRIO.gexp M r L d e 1) (valuation (TRIO.gexp M r L d e 1)) r := by
    apply t2GuardVal_of hXP hJ hCP hg
      (by rw [entry_gexp_pre h.len (by omega) 2 (by have := h.pos;omega)];exact h₂)
    intro c hc hl'
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hc
    exact ancP_r h.len h.pos h.anc hd₀ h₃ hd he hx (by simpa using (show a < 1*L by omega))
  have hh := copy_good3_gexp h.len h.pos h.anc hd₀ h₃ hd he hx h₂ hXP.toSInv.bumpE2
    hCN hCP hg hRP hK hKV hR hB ht hV
  have hm := Nat.mul_pos (by omega : 0 < 1) h.pos
  intro i hi hi'
  rw [TRIO.gexp_length h.len,Nat.succ_mul] at hi'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (hh a (by omega)).2.2.2.2


#print axioms copy2

end Ytosk.Inverse.Regularity


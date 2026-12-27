import Inverse.VaultFreeTest

/-! # Every root diagonal induces an embedding of its entire strict initial segment -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

variable {A : Mat} {e : Nat}
namespace Diag
variable (h : Diag A E e)
include h

theorem nonempty : E.1 ≠ [] := by rw [h.eq];simp

theorem below_cap (hd : D.1 = A ++ liftBy (e+1) M) (hz : col M 0 = (0,0,0)) :
    rank D < rank E := by
  rw [Peel.lex,hd,h.eq,TRIO.seqlex_append_cancel]
  cases M with
  | nil => rw [Woods.lift_nil];exact TRIO.seqlex_nil_iff.mpr (by simp)
  | cons a M =>
    change a = (0,0,0) at hz
    subst a
    rw [lift_shift,TRIO.shiftr01,List.map_cons]
    exact .inl (by simp [TRIO.collt])

theorem raises (hd : D.1 = A ++ liftBy (e+1) B.1) : rank B < rank D := by
  by_cases hn : B.1 = []
  · rw [BMRank.empty hn]
    apply BMRank.pos
    have hp := par_lt _ _ _ _ h.par
    exact List.length_pos_iff.mp (by rw [hd,List.length_append];omega)
  obtain ⟨S,n,hs,h₁,h₂⟩ := h.earlier hd (Principal.head B) hn
  rw [show B = S from Subtype.ext hs.symm]
  exact h₁.trans_lt h₂

theorem attach (hb : rank B < rank E) : standard (A ++ liftBy (e+1) B.1) := by
  rw [BMRank.eqn E h.nonempty,Ordinal.lt_iSup_iff] at hb
  obtain ⟨i,hi⟩ := hb
  apply Woods.down _ (by omega) A (S:=trio.step E i) _ (Order.lt_succ_iff.mp hi)
  rw [← h.step];exact (trio.step E (i+1)).2

theorem iff_below (hz : col M 0 = (0,0,0)) :
    standard (A ++ liftBy (e+1) M) ↔ standard M ∧ TRIO.seqlex M E.1 := by
  constructor
  · intro hd
    let D : trio.State := ⟨_,hd⟩
    have hr := h.below_cap (D:=D) rfl hz
    have hs : standard M := by
      by_cases hm : M = []
      · rw [hm];exact (h.zero ▸ (trio.step E 0).2 : standard [])
      obtain ⟨S,n,he,_⟩ := h.earlier (D:=D) rfl hz hm
      rw [← he];exact S.2
    exact ⟨hs,Peel.lex.mp ((h.raises (B:=⟨_,hs⟩) (D:=D) rfl).trans hr)⟩
  rintro ⟨hm,hl⟩
  exact h.attach (B:=⟨_,hm⟩) (Peel.lex.mpr hl)

def embed (h : Diag A E e) (B : trio.State) (hb : rank B < rank E) : trio.State := ⟨_,h.attach hb⟩

theorem range (hb : rank B < rank E) :
    rank B < rank (h.embed B hb) ∧ rank (h.embed B hb) < rank E :=
  ⟨h.raises rfl,h.below_cap rfl (Principal.head B)⟩

theorem ordered (hb : rank B < rank E) (hd : rank D < rank E) :
    rank (h.embed B hb) < rank (h.embed D hd) ↔ rank B < rank D := by
  rw [Peel.lex,Peel.lex];exact Woods.compare A _

theorem continuous (hb : rank B < rank E) (hm : B.1 ≠ [])
    (hz : col B.1 (B.1.length-1) ≠ (0,0,0)) (i : Nat) :
    trio.step (h.embed B hb) i =
      h.embed (trio.step B i) ((BMRank.decrease ⟨hm,i,rfl⟩).trans hb) :=
  Subtype.ext (Woods.move e A (Peel.move B hm hz) i).2

#print axioms iff_below
#print axioms range
#print axioms ordered
#print axioms continuous
end Diag
end Projection
end Ytosk.Inverse.Incline

import Inverse.VaultSocketPass

/-! # A finite certificate yields every member of the diagonal sequence -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

open Incline.Projection (Diag)
variable (h : Diag P E d) (ha : Atomic P)

namespace Path
variable {b s : T} {π : Nat → Bool}

def route (M : Mat) (p : Nat) (s : T) (π : Nat → Bool) :=
  π 0 && π p && (List.range p).all (check M π (valuation M) s)

variable (g : Seed P E b s) (hs : z < s)
  (ht : route E.1 P.length s π = true)
include h ha g hs ht

theorem map (x : T) (hx : isOT x = true) (hl : x < Om one) (he : s ≤ x)
    (hot : isOT (psi z (fs b x) z) = true) : applyAt P (d+1) x = psi z (fs b x) z := by
  obtain ⟨⟨hr,hp⟩,ho⟩ := (show (π 0 = true ∧ π P.length = true) ∧
      (List.range P.length).all (check E.1 π (valuation E.1) s) = true by
        simpa only [route,Bool.and_eq_true] using ht)
  have hat : Atomic E.1 := by
    refine ⟨h.nonempty,?_⟩
    intro i hi hi'
    rw [h.eq,List.length_append,List.length_singleton] at hi'
    rw [h.eq]
    rcases (show i ≤ P.length by omega).eq_or_lt with rfl|hh
    · rw [e0_of_col (show col (P ++ [(d+1,1,0)]) P.length = (d+1,1,0) from
        Blocks.col_right _ [(d+1,1,0)] 0)];omega
    rw [← entry_take _ _ hh,List.take_left];exact ha.2 _ hi hh
  have h₀ := (Weak.atomic_root hat E.2.1 E.2.2).symm.trans g.end_eq
  have H := solve h (equations h₀ hx hl (hs.trans_le he) he hot (consistent E.2.1 E.2.2)
    (by simp [h.eq]) hr ho)
  have hpn := ha.1
  have he' : (edit π (valuation E.1) b x).o P.length = x := by
    simp only [edit,if_neg (List.length_pos_iff.mpr hpn).ne',if_pos hp,value h]
    exact fs_Om_succ z x
  rw [he'] at H
  exact H

theorem series (n : Nat) : evaluate (expand E.1 (n+1)) = gamS z b s n :=
  Seed.series h ha g (map h ha g hs ht) n

theorem covers : Remaining.At E.1 :=
  Seed.covers h ha g (map h ha g hs ht)

#print axioms series
#print axioms covers
end Path
end Ytosk.Inverse.Socket


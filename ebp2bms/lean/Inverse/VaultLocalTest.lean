import Inverse.VaultLocalLower

/-! # A failed translation eventually violates a local inequality or regularity -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


def Band (M : Mat) (k j : Nat) : Prop :=
  k+2 ≤ j ∧ isOT (evaluate M) = true ∧ cof (evaluate M) = .omega ∧
    fs (evaluate M) (natT k) ≤ evaluate (expand M j) ∧ evaluate (expand M j) ≤ evaluate M

theorem obstruction_misses (h : Obstruction D) :
    ∃ k, ∀ n, k ≤ n → ∀ j, ¬ Band D.1 n j := by
  by_contra! hf
  have ht : Remaining.At D.1 := by
    obtain ⟨_,_,_,_,hot,_⟩ := hf 0
    refine ⟨hot,fun m => ?_⟩
    obtain ⟨i,hi,j,hj,_,hc,hb,_⟩ := hf m
    obtain ⟨p,hp,q,hq,_,_,_,hu⟩ := hf j
    exact ⟨j,by omega,((Nested.increasing hc).monotone hi).trans hb,
      (Recurrence.increasing h.large h.earlier (by omega : j < q)).trans_le hu⟩
  apply (defect_iff h.increasing).mp h.defect
  apply (Recurrence.limit_iff h.large h.earlier).mp
  apply BMRank.of_tree
  apply Forest.certify h.earlier h.large.atomic _ ht
  rw [← Weak.atomic_root h.large.atomic D.2.1 D.2.2]
  exact ht.1

#print axioms obstruction_misses
end Ytosk.Inverse.Vault.Sweep

namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)

open Vault.Sweep (Band)

def test (M : Mat) (r k : Nat) :=
  let N := expand M (k+2)
  let ρ := valuation M
  let σ := valuation N
  good M ρ && good N σ &&
  match par M 0 r with
  | none => true
  | some g =>
    (if col M r = bump M g then lt (σ.v g) (ρ.v g) else decide (σ.o g ≤ ρ.o g)) &&
    match par M 0 g with
    | none => true
    | some p => decide (col M g ≠ bump M p) || lt (σ.v p) (ρ.v p)

theorem accepted (h : Weighted.Case M r L) (ha : Atomic M) (hr : 0 < r)
    (ht : test M r k = true) : Band M k (k+2) := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨hm,hn⟩,hu⟩ := ht
  have hc : Case M r L := ⟨h.std,h.len,h.pos,h.par,h.zero,good_of hm⟩
  rw [h.step] at hn hu
  have hw : Upper M r (valuation M) (valuation (copies M r L (k+2))) := by
    constructor
    · intro g hg hg'
      rw [hg] at hu
      simp only [hg'.1,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hu
      exact hu.1
    · intro g hg he
      rw [hg] at hu
      simp only [he,↓reduceIte,Bool.and_eq_true] at hu
      exact hu.1
    · intro g p hg hp he
      rw [hg] at hu
      simp only [hp,he,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.and_eq_true] at hu
      exact hu.2
  have he := bounds hc ha hr k (good_of hn) hw
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact hc.good.ot_o _ (List.length_pos_iff.mpr ha.1)
  have hl := h.len
  have hx : M.length-1 = r+L := by omega
  have hz : col M (M.length-1) ≠ (0,0,0) := by
    rw [hx]
    intro he
    have := (par0_spec _).mp h.par
    have := e0_of_col he
    omega
  obtain ⟨a,b,hp⟩ := (path h.std ha hc.good hz).mpr (by simp [lastTy,hx,h.zero,h.e2])
  exact ⟨le_rfl,ho,hp.cof_omega,he⟩

theorem fails (h : Vault.Sweep.Obstruction D) (hc : Weighted.Case D.1 r L) (hr : 0 < r) :
    ∃ k, ∀ n, k ≤ n → test D.1 r n = false := by
  obtain ⟨k,hk⟩ := Vault.Sweep.obstruction_misses h
  exact ⟨k,fun n hn => Bool.eq_false_iff.mpr (fun ht => hk n hn _ (accepted hc h.large.atomic hr ht))⟩

#print axioms accepted
#print axioms fails

end Local
end Ytosk.Inverse.Horizontal

import Inverse.VaultRegularShift

/-! # Only the final counted child can change before the row-one copy -/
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

def Dec (N : Mat) (i : Nat) := (cvals N (valuation N) i).Pairwise (fun a b => b ≤ a)
include h

theorem oldList (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
    (hu : ∀ j, j ≤ r+L → DepX M (r+L) true j →
      (valuation (expand M n)).o j ≤ (valuation M).o j)
    (hi : i < r+L) : Dec (expand M n) i := by
  have hs : standard (expand M n) := ⟨.exp _ h.std.1,expand_ne_SRO h.std.1 _⟩
  have hl := h.len
  have I := h.inv
  have hc : CL (expand M n) i = CL M i := by
    rw [h.step]
    exact WfQnA2.CL_eq_t1 hl h.pos h.delta hn I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par h.zero _ hi
  rw [Dec,cvals_eq_mapC (consistent hs.1 hs.2),hc]
  obtain ⟨q,hq⟩ := par0_of_anc h.anc (by have := h.pos;omega)
  apply pairwise_lower_last (P:=DepX M (r+L) true) (cl_sorted _ _)
    (cl_vals (consistent h.std.1 h.std.2) hg (by omega : i < M.length)).2
  · intro j hj hd e he hje
    exact p1_dep hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.zero hq hi
      (cl_mem_children hj) (cl_mem_children he) hje hd (of_decide_eq_true (List.mem_filter.mp he).2)
  · intro j hj hd
    have := (mem_children (cl_mem_children hj)).2
    have hh : j ≠ r+L := by rintro rfl;exact hd .leaf
    exact ((unaffected h (partial_step h hn) (by omega : j < r+L)).1 hd).symm
  intro j hj hd
  exact hu _ (by have := (mem_children (cl_mem_children hj)).2;omega) hd

theorem earlierList (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
    (hv : ∀ i, i ≤ r+L → Single ((valuation (expand M n)).o i) ∧
      isOT ((valuation (expand M n)).v i) = true)
    (hy : ∃ y, (valuation (expand M n)).o (r+L) = psi ((valuation M).v r) y z)
    (hu : par M 0 (r+L) = some r → (valuation (expand M n)).o r ≤ (valuation M).o r)
    (hi : i < r+L) : Dec (expand M n) i := by
  apply oldList h hg hn _ hi
  intro j hj hd
  rcases hj.eq_or_lt with rfl|hl
  · obtain ⟨y,hy⟩ := hy
    rw [hy,o_last_t1 h.len (consistent h.std.1 h.std.2) hg h.par
      (by have := par1_entry_lt h.par;omega) h.zero]
    exact (psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _))).le
  exact ((engine h hg (partial_step h hn) hv hy hu j hl).1 hd).le

#print axioms earlierList

end Ytosk.Inverse.Regularity


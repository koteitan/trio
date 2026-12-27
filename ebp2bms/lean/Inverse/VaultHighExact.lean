import Inverse.VaultHighSum

/-! # Exact indices at 200 for every positive height -/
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

namespace Horizontal
open Vault.Tags (PlainAt first cons lengths tile_eq)
variable {X : List Segment}

theorem sequence (k : Nat) (L : Segment) (n : Nat) :
    cof (term k L) = .omega ∧ fs (term k L) (natT n) =
      psi z (app (high L k 1) (mulT (Om (unit L)) n)) z := by
  have hh : cof (app (high L k 1) (psi (unit L) one z)) = .omega := by
    rw [cof_app _ (by simp)]
    exact cof_succ_arg _ z
  have hu := omega_psi z hh n
  rw [fs_app _ (by simp),show fs (psi (unit L) one z) (natT n) = mulT (Om (unit L)) n from
    fs_succ_arg _ z _] at hu
  exact hu

variable (d : Placed k L) (hk : 0 < k) (hs : standard (matrix k L))
include d hk hs
theorem at_step (n : Nat) :
    evaluate (expand (matrix k L) (n+1)) = fs (term k L) (natT n) := by
  have ht : standard (expand (matrix k L) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have ho := (Normal.omega_ot (valid d hk (.inl rfl)) (sequence k L 0).1 n).1
  change isOT (fs (term k L) (natT n)) = true at ho
  rw [(sequence k L n).2] at ho ⊢
  apply append (expansion d hs n) d hk _ ht _ ho
  · exact fun _ hm => (List.eq_of_mem_replicate hm).symm ▸ d
  rw [List.map_replicate,summands_mulT_eq (x:=Om (unit L)) ⟨_,_,rfl⟩]

theorem zero_lt (n : Nat) :
    evaluate (expand (matrix k L) 0) < fs (term k L) (natT n) := by
  have he : expand (matrix k L) 0 = base k := by
    rw [matrix,split,tile_eq,Vault.Tags.repeat_mark (d:=1) (r:=0) _ (floor d hs)]
    simp
  rw [he,(sequence _ _ _).2]
  have ht : base k = (Snoc.first k).1 := by
    change _ = expand SRO k
    rw [expand_SRO_eq,base,show span k-1 = 1+3*k by unfold span;omega]
  rw [ht]
  obtain _|k := k
  · contradiction
  rw [← show A k = Snoc.first (k+1) from rfl,eval_top]
  apply psi_lt_psi_z_iff.mpr
  right
  refine ⟨rfl,?_⟩
  have hh : tw one (k+2) < high L (k+1) 1 := tw_lt (Layers.base_pos d 0) (k+2)
  exact hh.trans_le (le_app_self _ _)

theorem exact (i n : Nat) :
    evaluate (expand (matrix k L) i) = fs (evaluate (matrix k L)) (natT n) ↔ i = n+1 := by
  rw [value d hk hs]
  cases i with
  | zero => exact iff_of_false (zero_lt d hk hs _).ne (by omega)
  | succ i =>
    rw [at_step d hk hs,Nat.succ.injEq]
    exact (Nested.increasing (sequence k L 0).1).injective.eq_iff

theorem bounds : Remaining.At (matrix k L) := by
  rw [Remaining.At,value d hk hs]
  refine ⟨valid d hk (.inl rfl),fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [at_step d hk hs (n+1)]
  exact ⟨(Nested.increasing (sequence k L 0).1 (Nat.lt_succ_self n)).le,
    (Normal.omega_ot (valid d hk (.inl rfl)) (sequence k L 0).1 _).2⟩

#print axioms exact
#print axioms bounds
end Horizontal
end Ytosk.Inverse.Incline


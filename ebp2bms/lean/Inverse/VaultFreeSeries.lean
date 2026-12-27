import Inverse.VaultFreeLink

/-! # Every copy at an interior diagonal; the first copy is the zeroth approximant -/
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

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

namespace Cap
variable (hq : quiet P) (ha : Atomic P)
  (he : N = P ++ tile L ++ [(2,1,0)]) (hn : standard N)
  (ho : isOT (wrap (Snoc.arg P) (unit L) (Om one)) = true)

variable (hd : D.1 = P ++ tile L ++ [(2,1,0)]) (ih : Earlier D)
include d hq ha hd

theorem diagonal : Diag (P ++ tile L) D 1 :=
  ⟨hd,(view d hq ha hd (consistent D.2.1 D.2.2) (Principal.head D)).link⟩

include ih ho
theorem series (i : Nat) :
    evaluate (expand D.1 i) = seq (Snoc.arg P) (unit L) i := by
  have hg := diagonal d hq ha hd
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  induction i with
  | zero => rw [show expand D.1 0 = [] from hg.zero];rfl
  | succ i rec =>
    have ht := ih (trio.step D i) (.single ⟨hg.nonempty,i,rfl⟩)
    have hv := (Normal.omega_ot ho (limit hp 0).1 i).1
    rw [(limit hp i).2,advance hp,← rec] at hv
    have he' : expand D.1 (i+1) = P ++ block L (expand D.1 i) := by
      rw [block,← List.append_assoc];exact hg.step i
    rw [advance hp,← rec]
    exact Free.value d ht hq ha he' (trio.step D (i+1)).2 hv

theorem exact (i n : Nat) :
    evaluate (expand D.1 i) = fs (evaluate D.1) (natT n) ↔ i = n+1 := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  rw [link d hq ha hd D.2 ho,series d hq ha ho hd ih]
  cases i with
  | zero =>
    rw [(limit hp n).2,advance hp]
    exact iff_of_false (z_lt_psi _ _ _).ne (by omega)
  | succ i =>
    rw [← (limit (b:=Snoc.arg P) hp i).2,Nat.succ.injEq]
    exact (Nested.increasing (limit hp 0).1).injective.eq_iff

theorem bounds : Remaining.At D.1 := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  rw [Remaining.At,link d hq ha hd D.2 ho]
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [series d hq ha ho hd ih,← (limit (b:=Snoc.arg P) hp (i+1)).2]
  exact ⟨(Nested.increasing (limit hp 0).1 (Nat.lt_succ_self i)).le,
    (Normal.omega_ot ho (limit hp 0).1 _).2⟩

#print axioms exact
#print axioms bounds
end Cap
end Free
end Projection
end Ytosk.Inverse.Incline

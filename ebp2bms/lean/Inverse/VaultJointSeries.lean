import Inverse.VaultJointCap

/-! # At a tag targeted by an upgrade the two fundamental sequences interleave -/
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

namespace Joint
variable {σ : Valn}

namespace Cap
open Free.Cap (limit advance seq)
variable (ha : Atomic P) (he : N = P ++ tile L ++ [(2,1,0)]) (hn : standard N)
  (ho : isOT (Free.wrap (initial P N) (unit L) (Om one)) = true)

variable {u : T}

theorem left (h : isOT (Free.wrap b u x) = true) : isOT (psi z b z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,isOT_app_left (isOT_arg h),rfl,z_le _,?_⟩
  intro t ht
  exact comps_lt_prefix ht (comps_lt h _ (by rw [comps_app];exact List.mem_append_left _ ht))

theorem term (hu : one ≤ u) (h : isOT (Free.wrap b u (Om one)) = true) (i : Nat) :
    isOT (seq b u (i+1)) = true ∧ seq b u (i+1) < Om one := by
  have hp := (show z < one by decide).trans_le hu
  obtain ⟨hc,he⟩ := limit (b:=b) hp i
  rw [← he]
  have hh := Normal.omega_ot h hc i
  exact ⟨hh.1,hh.2.trans (psi_lt_om_iff.mpr (by decide : z < one))⟩

theorem valid (hu : one ≤ u) (h : isOT (Free.wrap b u (Om one)) = true)
    (hx : isOT x = true) (hl : x ≤ seq b u (n+1)) :
    isOT (Free.wrap b u x) = true := by
  have hp := (show z < one by decide).trans_le hu
  have hz := (term hu h 0).1
  have ho := (term hu h (n+1)).1
  rw [advance hp] at hz ho
  exact Free.valid hu hz ho (term hu h n).2 hx hl

variable (hd : D.1 = P ++ tile L ++ [(2,1,0)]) (ih : Earlier D)
  (hu : active P = true) (hot : isOT (Free.wrap (initial P D.1) (unit L) (Om one)) = true)
include d ha hd
theorem diagonal : Diag (P ++ tile L) D 1 :=
  ⟨hd,(view d ha hd (consistent D.2.1 D.2.2) (Principal.head D)).link⟩

include hu hot
theorem one_copy : evaluate (expand D.1 1) = psi z (initial P D.1) z := by
  have hg := diagonal d ha hd
  have hh : expand D.1 1 = P ++ row L [] (0+1) := by
    change (trio.step D (0+1)).1 = _
    rw [hg.step,hg.zero,row_succ,block,Woods.lift_nil,show row L [] 0 = [] from rfl]
    simp
  have hb := (link d ha hd D.2 hot).1
  have ho : isOT (psi z (app (initial P D.1) (mulT (Om (unit L)) 0)) z) = true := by
    rw [mulT,app_z_right];exact left hot
  have he' := read_blank d ha (trio.step D 1).2 hh hu hb ho
  rwa [mulT,app_z_right] at he'

include ih
theorem series (i : Nat) :
    seq (initial P D.1) (unit L) i < evaluate (expand D.1 (i+1)) ∧
    evaluate (expand D.1 (i+1)) < seq (initial P D.1) (unit L) (i+1) := by
  have h₁ : one ≤ unit L := (d.arg_small.1.outer d.arg_small.2).pos.le
  have hp := (show z < one by decide).trans_le h₁
  have hg := diagonal d ha hd
  induction i with
  | zero =>
    rw [one_copy d ha hd hu hot,advance hp]
    exact ⟨z_lt_psi _ _ _,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp)⟩)⟩
  | succ i rec =>
    have ht : Certified (expand D.1 (i+1)) :=
      ih (trio.step D (i+1)) (.single ⟨hg.nonempty,i+1,rfl⟩)
    have hv := valid h₁ hot ht.data.2.2.ot rec.2.le
    have hm : expand D.1 (i+1) ≠ [] := by
      intro h
      have := rec.1
      rw [h] at this;exact not_lt_z _ this
    have he' : expand D.1 (i+2) = P ++ block L (expand D.1 (i+1)) := by
      rw [block,← List.append_assoc];exact hg.step _
    rw [value (N:=expand D.1 (i+2)) d ht ha (trio.step D (i+2)).2 hm he' (link d ha hd D.2 hot).1 hv,
      advance hp (i+1),advance hp i]
    exact ⟨Free.strict _ _ rec.1,Free.strict _ _ (by rw [← advance hp];exact rec.2)⟩

theorem between (i : Nat) :
    fs (evaluate D.1) (natT i) < evaluate (expand D.1 (i+2)) ∧
    evaluate (expand D.1 (i+2)) < fs (evaluate D.1) (natT (i+1)) := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  rw [(link d ha hd D.2 hot).2,(limit hp i).2,(limit hp (i+1)).2]
  exact series d ha hd ih hu hot (i+1)

theorem bounds : Remaining.At D.1 := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (d.arg_small.1.outer d.arg_small.2).pos
  have h := (link d ha hd D.2 hot).2
  have ho : isOT (evaluate D.1) = true := by rw [h];exact hot
  have hc : cof (evaluate D.1) = .omega := by rw [h];exact (limit hp 0).1
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  have hh := between d ha hd ih hu hot i
  exact ⟨hh.1.le,hh.2.trans (Normal.omega_ot ho hc _).2⟩

#print axioms between
#print axioms bounds
end Cap
end Joint
end Projection
end Ytosk.Inverse.Incline

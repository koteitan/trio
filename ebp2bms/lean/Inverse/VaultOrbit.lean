import Inverse.VaultProjection

/-! # A uniform growth bound for the payload of a 200 -/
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

def headT (k : Nat) (L : Segment) : T := if k = 0 then z else high L k 1
def arg (k : Nat) (L : Segment) (x : T) := app (headT k L) (psi (unit L) x z)
def outer (k : Nat) (L : Segment) (x : T) := psi z (arg k L x) z
def orbit (k : Nat) (L : Segment) (n : Nat) := (outer k L)^[n] (psi z (high L k 1) z)

theorem mono (k : Nat) (L : Segment) : StrictMono (outer k L) :=
  fun _ _ h => Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩))

include d
theorem growth (h : x ≤ orbit k L n) : x < outer k L x := by
  induction n with
  | zero =>
    rcases (z_le x).eq_or_lt with rfl|hp
    · exact z_lt_psi _ _ _
    apply h.trans_lt
    change psi z (high L k 1) z < outer k L x
    refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)
    rw [arg,headT]
    split
    · rename_i he
      subst k
      rw [high,at_one]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hp⟩)
    exact lt_app_of (by simp)
  | succ n ih =>
    rcases le_or_gt x (orbit k L n) with hh|hh
    · exact ih hh
    rw [orbit,Function.iterate_succ_apply'] at h
    exact h.trans_lt (mono k L hh)

theorem eval_step (hs : standard (Diagonal.matrix k L)) (n : Nat) :
    evaluate (expand (Diagonal.matrix k L) (n+1)) = orbit k L n := by
  cases k with
  | succ k => exact Diagonal.at_step d (by omega) hs n
  | zero =>
    have ht := (Vault.Tags.Diagonal.copies d hs n).2
    refine (ht.roots.value ht.std.1 ht.std.2).trans ?_
    clear ht
    induction n with
    | zero =>
      rw [Vault.Tags.Diagonal.advance d]
      change psi z (Om (unit L)) z = psi z (high L 0 1) z
      rw [high,at_one];rfl
    | succ n ih =>
      rw [Vault.Tags.Diagonal.advance d (n+1),ih];unfold orbit; rw [Function.iterate_succ_apply'];rfl

theorem earlier (hs : standard (Diagonal.matrix k L)) (ih : Earlier D)
    (he : D.1 = Groups.chain k L ++ liftBy 2 M) (hm : M ≠ []) (hz : col M 0 = (0,0,0)) :
    Certified M ∧ ∃ n, evaluate M ≤ orbit k L n := by
  let E : trio.State := ⟨_,hs⟩
  have ht : Diag (Groups.chain k L) E 1 := by
    refine ⟨rfl,?_⟩
    cases k with
    | zero => exact (Vault.Tags.Diagonal.link d hs).1
    | succ k => exact (Diagonal.link d (by omega) hs).1
  obtain ⟨S,n,hS,hl,hu⟩ := ht.earlier he hz hm
  have hc := ih S (BMRank.rank_lt_iff.mp (hl.trans_lt hu))
  have hg := ih (trio.step E (n+1)) (BMRank.rank_lt_iff.mp hu)
  rw [← hS]
  refine ⟨hc,n,?_⟩
  rw [← eval_step d hs]
  exact le_of_not_gt (fun h => hl.not_gt ((Woods.tree_lt hg hc).mpr h))

theorem valid_arg (hot : isOT x = true) (hl : x < Om one) :
    isOT (arg k L x) = true := by
  have hp : one < unit L := (d.arg_small.1.outer d.arg_small.2).pos
  have ho : isOT (psi (unit L) x z) = true := by
    refine isOT_psi_iff.mpr ⟨(Layers.single d).1,hot,rfl,z_le _,?_⟩
    rw [comps_nil_of_lt_Om hot (hl.trans_le (le_psi_sub hp.le))]
    simp
  rw [arg,headT]
  split
  · exact ho
  rename_i hh
  apply isOT_app_of (high_ot d _ _) ho
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (psi_lt_psi_z_iff.mpr (.inl (under d (Nat.pos_of_ne_zero hh)))).le

theorem valid_outer (hot : isOT x = true) (hl : x < Om one) (hg : x < outer k L x) :
    isOT (outer k L x) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,valid_arg d hot hl,rfl,z_le _,?_⟩
  have hb : high L k 1 ≤ arg k L x := by
    rw [arg,headT]
    split
    · rename_i he
      subst k;rw [high,at_one]
      rcases (z_le x).eq_or_lt with rfl|hh
      · exact le_rfl
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le
    exact le_app_self _ _
  intro q hq
  rw [arg,comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · rw [headT] at hq
    split at hq
    · contradiction
    exact (comps_lt (large d).outer _ hq).trans_le hb
  simp [comps,lt_z_false] at hq
  rcases hq with rfl|hq|hq
  · exact hl.trans_le ((high_gt d _ _).le.trans hb)
  · cases x with
    | z => contradiction
    | psi a b c =>
      have hh := lt_of_le_of_lt (head_le_self _) hg
      change psi a b z < psi z (arg k L _) z at hh
      rcases psi_lt_psi.mp hh with h1 | ⟨rfl,h1⟩ | ⟨_,_,h1⟩
      · exact (not_lt_z _ h1).elim
      · exact lt_of_le_of_lt (comps_tail_le hot (le_refl (psi z b z)) q hq) h1
      · exact (not_lt_z _ h1).elim
  apply lt_of_lt_of_le _ hb
  apply comps_lt (large d).outer
  rw [high,at_one];exact sub_comps hq _

#print axioms earlier
#print axioms valid_outer
end Projection
end Ytosk.Inverse.Incline


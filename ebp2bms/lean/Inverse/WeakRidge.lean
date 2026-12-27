import Inverse.WeakNormal

/-! # Certifying the whole (110)(221) interval from its left endpoint -/
namespace Ytosk.Inverse.Weak.Nodes
open Levels (stairs stairs_eq)
open T Forest Graft Relation Normal
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat}
  {A B C L R M N P : Mat} {D E : trio.State}

open Ridge
open Low (part Large)

theorem limit_raw (s : Base P b) (h : Large P (Lift.W)) (hs : standard (limit P)) :
    Snoc.arg (limit P) = lastArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := prefix_terms (limit_boundary s.atomic hi)
    (show (limit P).take P.length = P by rw [limit,diag,List.append_assoc,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(limit_kids s.atomic hi).1,List.map_append,he,List.map_singleton,
    end_value s.atomic hi (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (part Lift.W) = true)) h)

theorem ceiling_ot (hb : Lift.W ≤ b) (s : Base P b) (h : Large P (Lift.W)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, part (Lift.W) ≤ q := by
    exact s.ge h
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (part (Lift.W)) = true) hh
  have hl : Lift.W < lastArg b := by
    have hx := (app_lt_app_left_iff b).mpr (show z < part (Lift.W) from z_lt_psi _ _ _)
    rw [app_z_right] at hx; exact hb.trans_lt hx
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [lastArg,comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = Lift.W ∨ g = one ∨ g = z := by
    change g ∈ [Lift.W,z,one,z,z] at h'; simp at h'; tauto
  rcases he with rfl|rfl|rfl
  · exact hl
  · exact lt_trans (by decide : one < Lift.W) hl
  exact (z_le _).trans_lt hl


theorem limit_tree (s : Base P b) (hl : Lift.W ≤ b) (hp : Large P Lift.W)
    (hs : standard (limit P)) : Tree (limit P) (ceiling b) := by
  have hr : Roots (limit P) (ceiling b) :=
    s.extend (limit_atomic s.atomic) hs.1 hs.2 (limit_raw s hp hs) (ceiling_ot hl s hp)
  suffices Solved P b ⟨_,hs⟩ (ceiling b) from this.1
  apply solved_seq (limit_atomic s.atomic).1 hr (limit_cof _)
  · intro n
    have he : expand (limit P) (n+2) = P ++ stairs (n+2) := stairs_eq _ _
    change ∃ t, Rep _ _ (expand (limit P) _) t ∧ _
    rw [he]
    refine ⟨_,stair_rep _ _ _,?_,?_,?_⟩
    · rw [← limit_fs];exact (omega_ot hr.ot (limit_cof _) _).1
    · rw [← limit_fs];exact (increasing _ (by omega : n < n+2)).le
    rw [← limit_fs];exact (omega_ot hr.ot (limit_cof _) _).2
  intro E _ _ he ho
  exact (resolve s hp hl he ho).1

#print axioms limit_tree
end Ytosk.Inverse.Weak.Nodes

namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Upper
open Copies (Prefix)
variable {R N : Mat} {m k : Nat}

open Low (part)

theorem ridge : Step 1 Lift.W := by
  refine ⟨le_rfl,by decide,?_⟩
  intro A b h s hl
  have he : Snoc.arg h.cap.1 = Ridge.lastArg (Snoc.arg A.1) :=
    Nodes.limit_raw s hl h.standard
  have ht : Bound Lift.W (Snoc.arg h.cap.1) := by
    rw [he]
    unfold Bound Ridge.lastArg
    rw [summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part Lift.W from List.mem_singleton.mp hq]
  exact ⟨Ridge.lastArg b,⟨h.next.large.atomic,Nodes.limit_tree s (height s h.above) hl h.standard,fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩



theorem ridge_rank_iff : Complete ↔ ∀ A, Earlier A → Pending 1 A → Correct A :=
  rank_iff ridge

theorem ridge_bounds_iff : Complete ↔ ∀ A, Earlier A → Pending 1 A → Remaining.At A.1 :=
  bounds_iff ridge

theorem forced (h : Pending 1 A) (hi : i < A.1.length) (hc : col A.1 i = (1,1,0)) :
    i+1 < A.1.length ∧ col A.1 (i+1) = (2,2,1) := by
  obtain ⟨hu,h1,h2⟩ := next A.2 h.1.clean hi hc
  have hl := (Cap.next A.2 h.1.clean.low hi hc).2.1
  have hv := (sInvX_std' A.2.1).resolve_left A.2.2
  have hp : par A.1 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hc]
    exact ⟨by omega,by omega,by intros;omega⟩
  have he := hv.r0p _ _ hp
  rw [e0_of_col hc] at he
  exact ⟨hu,by rw [col_eq_entries,he,h1,le_antisymm (hv.z2 _) h2]⟩

#print axioms ridge_rank_iff
#print axioms ridge_bounds_iff
#print axioms forced
end Upper
end Ytosk.Inverse.Weak

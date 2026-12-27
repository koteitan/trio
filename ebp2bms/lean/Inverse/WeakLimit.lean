import Inverse.WeakOmega

/-! # Extending a certificate through the first fixed point of the (110) construction -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

def Strong (P : Mat) := Low.Large P (Om one)
namespace Insert
open Low

theorem limit_raw (s : Base P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Snoc.arg (limit P) = lastArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := prefix_terms (limit_boundary s.atomic hi)
    (show (limit P).take P.length = P by rw [limit,diag,List.append_assoc,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(limit_kids s.atomic hi).1,List.map_append,he,List.map_singleton,
    end_value s.atomic hi (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (part (Om one)) = true)) h)

theorem ceiling_ot (s : Base P b) (h : Large P (Om one)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, part (Om one) ≤ q := by
    exact s.ge h
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (part (Om one)) = true) hh
  have hl : Om one < lastArg b := by
    have hv : Om one < part (Om one) := by decide
    cases b with
    | z => exact hv
    | psi a y c =>
      exact (hv.trans_le (hh _ List.mem_cons_self)).trans_le
        (head_le_self (app (psi a y c) (part (Om one))))
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [lastArg,comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = Om one ∨ g = z := by
    change g ∈ [Om one,z,z,z] at h'; simpa using h'
  rcases he with rfl|rfl
  · exact hl
  exact (z_le _).trans_lt hl

theorem limit_roots (s : Base P b) (h : Strong P) (hs : standard (limit P)) :
    Roots (limit P) (ceiling b) :=
  s.extend (limit_atomic s.atomic) hs.1 hs.2 (limit_raw s h hs) (ceiling_ot s h)

theorem limit_kid (s : Base P b) (h : Large P (Om one)) (hs : standard (limit P)) (n : Nat) :
    Tree (expand (limit P) n) (Low.tower b n) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  induction n with
  | zero =>
    rw [limit_expand s.atomic hi]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have hh : standard (expand (limit P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [limit_step s.atomic hi] at hh ⊢
    exact build ih s (h.mono (val_lt_Om1 (Tower.val ih)).le) (tower_below _ _) hh

theorem limit_tree (s : Base P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Tree (limit P) (ceiling b) := by
  have hr := limit_roots s h hs
  refine .node (Low.tower b) hs.1 hs.2 hr (fun n _ => limit_kid s h hs n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← limit_fs_eq]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot (limit_cof b) _ hy hl
  rw [limit_fs_eq] at he
  exact ⟨n+1,he.le⟩

theorem limit_seed (s : Base P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Base (limit P) (lastArg b) ∧ Large (limit P) (Om one) := by
  have he := limit_raw s h hs
  have hl : Large (limit P) (Om one) := by
    unfold Large
    rw [he,lastArg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part (Om one) from List.mem_singleton.mp hq]
  exact ⟨⟨limit_atomic s.atomic,limit_tree s h hs,
    
    fun q hq => (part_le _).trans (hl q hq)⟩,hl⟩


end Insert

theorem strong_limit (ha : Atomic P) (hf : Free P) (ht : Certified P) (hl : Strong P)
    (hs : standard (limit P)) : Certified (limit P) ∧ Strong (limit P) := by
  obtain ⟨b,s⟩ := base ha hf ht
  obtain ⟨hb,hu⟩ := Insert.limit_seed s hl hs
  refine ⟨?_,hu⟩
  unfold Certified;rw [hb.tree.eval];exact hb.tree

theorem fan_strong : Strong Fan.summit.1 := by
  have he : Snoc.arg Fan.summit.1 = Mountain.upper (app Lift.W one) := by decide
  unfold Strong Low.Large
  rw [he]
  intro q hq
  rw [show q = Mountain.upper (app Lift.W one) from List.mem_singleton.mp hq]
  decide

theorem fan_base : Base Fan.summit.1 (Mountain.upper (app Lift.W one)) :=
  ⟨fan_regular.atomic,Fan.summit_tree,Fixed.high (Tower.inv Fan.summit_tree) fan_regular.free
    (consistent Fan.summit.2.1 Fan.summit.2.2)⟩

set_option maxHeartbeats 800000 in
theorem fan_cap : standard (limit Fan.summit.1) := Locate.accepts_iff.mp (by decide)

theorem fan_tree : Tree (limit Fan.summit.1) (ceiling (Mountain.upper (app Lift.W one))) :=
  Insert.limit_tree fan_base fan_strong fan_cap

#print axioms strong_limit
#print axioms fan_tree
end Ytosk.Inverse.Weak

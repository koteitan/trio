import Inverse.VaultFreeRead

/-! # Well-formedness is inherited by all smaller countable arguments -/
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

variable {u : T}

def wrap (b u x : T) := psi z (app b (psi u x z)) z

theorem strict (b u : T) : StrictMono (wrap b u) :=
  fun _ _ h => Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩))

theorem countable {a c : T} (ho : isOT (psi z a c) = true)
    (hx : x < Om one) (hh : x ∈ comps z a) : x < psi z a z := by
  cases x with
  | z => exact z_lt_psi _ _ _
  | psi u v w =>
    have hu : u = z := by
      have h := psi_lt_om_iff.mp (show psi u v z < Om one from (head_le_self _).trans_lt hx)
      exact (z_le _).antisymm' (by
        rcases (z_le u).eq_or_lt with rfl|hp
        · exact le_rfl
        exact ((one_le_of_ne_z hp.ne').not_gt h).elim)
    subst u
    have hv : v ∈ comps z a := comps_trans hh v (by simp [comps,lt_z_false])
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(isOT_psi_iff.mp ho).2.2.2.2 v hv⟩)

theorem grows (ho : isOT (wrap b u x) = true) (hx : x < Om one) : x < wrap b u x :=
  countable ho hx (by simp [comps_app,comps,lt_z_false])

theorem down (ho : isOT (wrap b u x) = true) (hx : x < Om one)
    (hy : isOT y = true) (hl : y ≤ x) : y < wrap b u y := by
  by_contra! h
  obtain ⟨a,c,he,h₁,h₂⟩ := le_between_psi h (hl.trans (grows ho hx).le)
  obtain ⟨r,rfl,h₃,h₄⟩ := le_between_app h₁ h₂
  obtain ⟨v,w,rfl,h₅,h₆⟩ := le_between_psi h₃ h₄
  rw [he] at hy h₅
  have hh := countable hy (h₆.trans_lt hx) (by simp [comps_app,comps,lt_z_false])
  exact ((head_le_self _).trans h₅).not_gt hh

theorem valid (hu : one ≤ u) (hs : isOT (wrap b u z) = true)
    (ho : isOT (wrap b u x) = true) (hx : x < Om one)
    (hy : isOT y = true) (hl : y ≤ x) : isOT (wrap b u y) = true := by
  have ht := isOT_arg ho
  have hi := isOT_app_right ht
  have hh : psi u y z ≤ psi u x z := by
    rcases hl.eq_or_lt with rfl|h
    · exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩)).le
  have h₁ : isOT (psi u y z) = true := by
    refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp hi).1,hy,rfl,z_le _,?_⟩
    rw [comps_nil_of_lt_Om hy ((hl.trans_lt hx).trans_le (le_psi_sub hu))]
    simp
  have hb : ∀ q ∈ summands b, psi u y z ≤ q := fun _ hq => hh.trans (summand_ge_of_app ht hq)
  have hm : Om u ≤ psi u y z := by
    rcases (z_le y).eq_or_lt with rfl|hp
    · exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hp⟩)).le
  have h₂ : Om u ≤ app b (psi u y z) := by
    cases b with
    | z => exact hm
    | psi a q c => exact (hm.trans (hb _ List.mem_cons_self)).trans (head_le_self (app (psi a q c) _))
  refine isOT_psi_iff.mpr ⟨rfl,isOT_app_of (isOT_app_left ht) h₁ hb,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · exact (comps_lt_prefix hq (comps_lt ho _ (by rw [comps_app];exact List.mem_append_left _ hq))).trans_le
      (le_app_self _ _)
  simp [comps,lt_z_false] at hq
  rcases hq with rfl|hq|hq
  · exact (hl.trans_lt hx).trans_le ((le_psi_sub hu).trans h₂)
  · have hg := down ho hx hy hl
    cases y with
    | z => contradiction
    | psi a v c =>
      have h := lt_of_le_of_lt (head_le_self _) hg
      change psi a v z < psi z (app b (psi u _ z)) z at h
      rcases psi_lt_psi.mp h with h1 | ⟨rfl,h1⟩ | ⟨_,_,h1⟩
      · exact (not_lt_z _ h1).elim
      · exact (comps_tail_le hy (le_refl (psi z v z)) q hq).trans_lt h1
      · exact (not_lt_z _ h1).elim
  exact (comps_lt hs q (by simp [comps_app,comps,lt_z_false,hq])).trans_le (app_le_app_left b hm)

#print axioms down
#print axioms valid
end Free
end Projection
end Ytosk.Inverse.Incline

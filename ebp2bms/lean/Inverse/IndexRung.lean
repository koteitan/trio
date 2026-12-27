import Inverse.IndexFrame

/-! # Adding a smaller last summand at a given depth in a tower -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k m l : Nat} {x y : T}


structure Below (s x : T) : Prop where
  ot : isOT (F 0 s) = true
  small : s < E0
  tower_gap : ∀ n, Gap s (tower s z (n+1))
  xot : isOT x = true
  lt : x < s

def tipArg (s x : T) (m : Nat) := app (tower s z m) (Om x)

theorem tip_gt (s x : T) (m : Nat) : tower s z m < tipArg s x m := by
  simpa [tipArg] using (app_lt_app_left_iff (tower s z m)).mpr (z_lt_psi x z z)

theorem tip_upper (s x : T) (m i : Nat) :
    tower s z (m+i) < tower s (tipArg s x m) i := by
  induction i with
  | zero => exact tip_gt _ _ _
  | succ i ih => exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ih⟩)

namespace Below
variable (h : Below s x)
include h

theorem lower (b : T) : Om x < psi s b z := psi_lt_psi.mpr (.inl h.lt)

theorem small_comps : ∀ g ∈ comps z (Om x), g < Om s := by
  intro g hg
  rcases (z_le x).eq_or_lt with he|hp
  · rw [← he] at hg
    have he' : g = z := List.mem_singleton.mp hg
    rw [he'];exact z_lt_psi _ _ _
  apply lt_trans _ (h.lower z)
  apply tw_comps (x := x) 1 (z_lt_psi _ _ _) _ _ hg
  intro q hq
  apply (comps_z_lt_of_lt_E0 h.xot (h.lt.trans h.small) q hq).trans
  exact (h.lt.trans h.small).trans ((by decide : E0 < Om one).trans_le
    (by rcases lt_or_eq_of_le (one_le_of_ne_z hp.ne') with h|h
        · exact (psi_lt_psi.mpr (.inl h)).le
        rw [h];exact le_rfl))

theorem base_gap : Gap s (Om x) := by
  have ho : isOT s = true := isOT_sub (isOT_psi_iff.mp h.ot).2.1
  have hu : isOT (Om x) = true := tw_ot h.xot 1
  have ht : Om s < psi s (Om x) z := psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)
  have h₁ : isOT (psi s (Om x) z) = true := by
    refine isOT_psi_iff.mpr ⟨ho,hu,rfl,z_le _,?_⟩
    simp [Om,comps,show Ytosk.lt x s = true from h.lt]
  refine ⟨isOT_psi_iff.mpr ⟨rfl,h₁,rfl,z_le _,?_⟩,z_lt_psi _ _ _⟩
  intro t ht'
  rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at ht'
  apply lt_trans _ ht
  rcases List.mem_cons.mp ht' with rfl|ht'
  · exact h.lower z
  rcases List.mem_append.mp ht' with hh|hh
  · exact h.small_comps _ hh
  apply comps_lt h.ot
  change t ∈ comps z (psi s z z)
  rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ hh)

theorem tip_gap (m : Nat) : Gap s (tipArg s x m) ∧ tipArg s x m < psi s (tipArg s x m) z := by
  cases m with
  | zero => exact ⟨h.base_gap,h.lower _⟩
  | succ m =>
    have hg := h.tower_gap m
    have hu := (isOT_psi_iff.mp hg.ot).2.1
    have hq := (isOT_psi_iff.mp hu).2.1
    have hs : isOT (Om x) = true := tw_ot h.xot 1
    have ht : isOT (tipArg s x (m+1)) = true := isOT_app_of hq hs (by
      intro q h'
      have he : q = tower s z (m+1) := List.mem_singleton.mp h'
      rw [he];exact (h.lower _).le)
    have he : psi s (tower s z (m+1)) z < psi s (tipArg s x (m+1)) z :=
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tip_gt _ _ _⟩)
    have hl : tipArg s x (m+1) < psi s (tipArg s x (m+1)) z :=
      psi_lt_psi.mpr (.inr (.inl ⟨rfl,(tower_lt _ m).trans (tip_gt _ _ _)⟩))
    have hc (t : T) (ht' : t ∈ comps z (tipArg s x (m+1))) : t < psi s (tipArg s x (m+1)) z := by
      rw [tipArg,comps_app] at ht'
      rcases List.mem_append.mp ht' with hh|hh
      · apply lt_trans _ he
        apply comps_lt hg.ot
        rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hh)
      exact (h.small_comps t hh).trans (psi_lt_psi_z_iff.mpr
        (.inr ⟨rfl,(z_le _).trans_lt (tip_gt _ _ _)⟩))
    have hw : isOT (psi s (tipArg s x (m+1)) z) = true :=
      isOT_psi_iff.mpr ⟨isOT_sub hu,ht,rfl,z_le _,by
        intro t h'
        rw [tipArg,comps_app,comps_nil_of_lt_Om hs (h.lower z),List.append_nil] at h'
        exact (comps_lt hu _ h').trans (tip_gt _ _ _)⟩
    refine ⟨⟨isOT_psi_iff.mpr ⟨rfl,hw,rfl,z_le _,?_⟩,(z_le _).trans_lt (tip_gt _ _ _)⟩,hl⟩
    intro t ht'
    rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at ht'
    rcases List.mem_cons.mp ht' with rfl|ht'
    · exact hl
    rcases List.mem_append.mp ht' with hh|hh
    · exact hc _ hh
    apply lt_trans _ he
    apply comps_lt hg.ot
    rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hh)

theorem rung (m i : Nat) : Gap s (tower s (tipArg s x m) i) :=
  (h.tip_gap m).1.iterate (h.tip_gap m).2 i

end Below
#print axioms Below.rung
end Ytosk.Inverse.Index


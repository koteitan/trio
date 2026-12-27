import Inverse.Convoy

/-! # Ordered sequences of markers with countable arguments -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
variable {L S : Cargo}

structure Bundle (L : Cargo) : Prop where
  sound : Sound L
  ot : isOT (weight L) = true

theorem Bundle.nil : Bundle [] := ⟨by simp [Sound],rfl⟩

theorem Bundle.left (h : Bundle (L++S)) : Bundle L :=
  ⟨fun _ hh => h.sound _ (List.mem_append_left _ hh),isOT_app_left (weight_app L S ▸ h.ot)⟩
theorem Bundle.right (h : Bundle (L++S)) : Bundle S :=
  ⟨fun _ hh => h.sound _ (List.mem_append_right _ hh),isOT_app_right (weight_app L S ▸ h.ot)⟩

theorem upper_ge (x : T) : Lift.W ≤ upper x := by
  rcases (z_le x).eq_or_lt with rfl|hl
  · exact le_rfl
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)).le

theorem upper_ot (h : Tree M x) : isOT (upper x) = true := by
  have hv := val_lt_Om1 (Tower.val h)
  have ht := h.data.2.2.ot
  refine isOT_psi_iff.mpr ⟨by decide,ht,rfl,z_le _,?_⟩
  rw [comps_nil_of_lt_Om ht (hv.trans (show Om one < Lift.W by decide))]
  simp

theorem weight_mem : ∀ {L : Cargo} {q : T}, q ∈ summands (weight L) → Lift.W ≤ q
  | (_,_)::_,_,h => by
    rw [weight,summands_app] at h
    rcases List.mem_append.mp h with h|h
    · rw [List.mem_singleton.mp h]; exact upper_ge _
    exact weight_mem h

theorem Bundle.mass (h : Bundle L) (hn : L ≠ []) : Mass (weight L) := by
  refine ⟨h.ot,?_,fun _ hq => weight_mem hq⟩
  cases L with
  | nil => contradiction
  | cons m L =>
    rw [weight];exact (upper_ge _).trans (le_app_self _ _)

theorem Bundle.node (h : Bundle L) (r : Nat) : isOT (Levels.node r (weight L)) = true := by
  by_cases hn : L = []
  · subst L;exact isOT_om.mpr (isOT_natT _)
  refine isOT_psi_iff.mpr ⟨isOT_natT _,h.ot,rfl,z_le _,?_⟩
  intro q hq
  apply lt_of_lt_of_le _ (h.mass hn).ge
  have hs := h.sound
  have hl : q ∈ comps one (weight L) := comps_mono (Strip.mono.monotone (by omega : 1 ≤ r+1)) hq
  clear hq hn h
  induction L with
  | nil => contradiction
  | cons m L ih =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := hs _ List.mem_cons_self
    have hv := val_lt_Om1 (Tower.val ht)
    rw [weight,comps_app] at hl
    rcases List.mem_append.mp hl with hh|hh
    · rw [upper,comps,if_neg (by decide),comps_nil_of_lt_Om ht.data.2.2.ot hv,
        show comps one wT = [] by decide] at hh
      have he : q = x := by simpa [comps] using hh
      rw [he]; exact hv.trans (by decide)
    exact ih (fun _ he => hs _ (List.mem_cons_of_mem _ he)) hh

theorem row_lift (d r j : Nat) (L : Cargo) :
    liftBy j (row d r L) = row (d+j) r L := by
  induction L with
  | nil => exact lift_nil _
  | cons m L ih =>
    obtain ⟨M,x⟩ := m
    rw [row_cons,row_cons,← ih]
    simp [box,lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def bare (n : Nat) : Cargo := List.replicate n ([],z)

theorem bare_row (d r n : Nat) : row d r (bare n) = tags d r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change row d r (([],z)::bare n) = _
    rw [row_cons,ih,tags_next,box,lift_nil];rfl

theorem bare_weight (n : Nat) : weight (bare n) = pile n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change weight (([],z)::bare n) = _
    rw [weight,ih];rfl

theorem bare_bundle (n : Nat) : Bundle (bare n) := by
  refine ⟨?_,by rw [bare_weight];exact isOT_mulT (by decide : isOT Lift.W = true) ⟨_,_,rfl⟩ _⟩
  intro q hq
  obtain rfl := (List.mem_replicate.mp hq).2
  exact Normal.empty_tree

#print axioms Bundle.node
end Ytosk.Inverse.Mountain

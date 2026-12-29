import Inverse.VaultReturnFit

/-! # Exact evaluation at every shorter aligned prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem plain_rows (hdj : d < j) (ht : 0 < t) (hl : j+t ≤ M.length)
    (hi : entry M 2 d = 0) (hj : entry M 2 j = 0) (same : Aligned M d j t)
    (h : ∀ x, d < x → x ≤ d+t → entry M 0 d < entry M 0 x)
    (sync : ∀ u, u < t → (valuation (M.take (d+t))).o (d+u) =
      (valuation (M.take (j+t))).o (j+u)) :
    kids (M.take (j+t)) j = kids (M.take (d+t)) d := by
  have lift : Lift (M.take (j+t)) (M.take (d+t)) j d t := by
    refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hj],?_⟩,
      ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,?_,?_,?_⟩
    · intro a ha
      apply path_of_depth (by omega)
      intro x hx hx'
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx.le
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
      have := (same u (by omega)).1
      have := h (d+u) (by omega) (by omega)
      omega
    · intro a ha
      apply path_of_depth (by omega)
      intro x hx hx'
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact h x hx (by omega)
    · intro a ha
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
        entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact (same a ha).1.symm
    · intro a ha
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact (same a ha).2.1.symm
    · intro a ha
      rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
      exact (same a ha).2.2.symm
  obtain ⟨L,len,hr,hl'⟩ := lift.kids ht
  simp only [Nat.add_zero] at hr hl'
  have eq : L.filter ((fun b => decide (Counted (M.take (j+t)) j b)) ∘ (j + ·)) =
      L.filter ((fun b => decide (Counted (M.take (d+t)) d b)) ∘ (d + ·)) := by
    apply List.filter_congr
    intro u hu
    have hm : j+u ∈ children (M.take (j+t)) j := by rw [hr];exact List.mem_map_of_mem hu
    have := (mem_children hm).1
    exact decide_eq_decide.mpr (lift.contributes ht (len u hu) (by omega))
  unfold Divergence.kids CL
  rw [hr,hl',List.filter_map,List.filter_map,eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro u hu
  exact (sync u (len u (List.mem_filter.mp hu).1)).symm

theorem RaisedAt.plain_rows (rise : RaisedAt M d j t s c) (g : Chain M d j t)
    (hu : 0 < u) (le : u ≤ t-s) :
    kids (M.take (j+s+u)) (j+s) = kids (M.take (d+s+u)) (d+s) := by
  have := g.before
  have := g.size
  have hs := rise.late
  have e := g.same s (by omega)
  apply Cut.plain_rows (by omega) hu (by omega) (e.2.2.trans rise.bottom) rise.bottom
  · intro a ha
    have he := g.same (s+a) (by omega)
    simp only [← Nat.add_assoc] at he
    exact ⟨by have := he.1;have := e.1;omega,he.2⟩
  · exact fun x hx hx' => anc0_interval ((anc0_of_child rise.child).trans rise.path) x hx (by omega)
  intro a ha
  simpa only [Nat.add_assoc] using (g.sync (s+u) (by omega) (s+a) (by omega)).1

theorem Immediate.plain_rows (hs : standard M) (hv : Prior M)
    (f : Immediate M i a) (g : Fit M i a 0 t) (hu : 0 < u) (le : u ≤ t) :
    kids (M.take (a+u)) a = kids (M.take (i+u)) i := by
  have same : Aligned M i a u := fun _ h => (plain_match g.depth).mp g.same _ (by omega)
  have hl : a+u ≤ M.length := by have := g.size;omega
  exact Cut.plain_rows g.before hu hl f.zero f.bottom same (f.deep_left g.before same)
    (fun v hv' => (f.synced hs hv hl same u le_rfl v hv').1)


#print axioms RaisedAt.plain_rows
#print axioms Immediate.plain_rows
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnRevalueOutput

/-! # Strict growth through the two child sums of an index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {ρ : Valn}

theorem Revalue.term (f : Revalue M x ρ) (xi : x < i) (ch : j ∈ children M i) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · exact isOT_omega (isOT_sumN _ (List.forall_mem_map.mpr fun _ h =>
      f.ot _ ((xi.trans (mem_children ch).1).trans (mem_children h).1) (mem_children h).2))
  rfl

theorem Revalue.weight (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (f : Revalue (M.take p) x ρ) (xi : x < i)
    (top : entry (M.take p) 2 i ≠ 0)
    (step : ∀ j ∈ children (M.take p) i, col (M.take p) j = bump (M.take p) i →
      ∀ k ∈ children (M.take p) j, FitsO M p ρ k) :
    bumpW (M.take p) ρ i = bumpW (M.take p) (valuation (M.take p)) i ∨
    bumpW (M.take p) ρ i < bumpW M (valuation M) i := by
  by_cases all : ∀ j ∈ children (M.take p) i, col (M.take p) j = bump (M.take p) i →
      ∀ k ∈ children (M.take p) j, ρ.o k = (valuation (M.take p)).o k
  · left
    have eq : (children (M.take p) i).map (bumpTerm (M.take p) ρ i) =
        (children (M.take p) i).map (bumpTerm (M.take p) (valuation (M.take p)) i) := by
      apply List.map_congr_left
      intro j hj
      unfold bumpTerm
      split
      · next e => rw [List.map_congr_left (all j hj e)]
      rfl
    unfold bumpW
    rw [eq]
  right
  push Not at all
  obtain ⟨j,ch,eq,k,child,ne⟩ := all
  have sub := step j ch eq k child
  have inc := sub.strict ne
  have less := sub.le.trans_lt inc
  have kl := (mem_children child).2
  rw [List.length_take] at kl
  have := (mem_children ch).1
  have := (mem_children child).1
  obtain ⟨A,row⟩ := grew_last hs hv hl.le top ch (anc0_of_child child) (by omega) less
  obtain ⟨B,last⟩ := grew_last hs hv hl.le (by rw [show entry (M.take p) 2 j = 1 from e2_of_col eq];decide)
    child (.refl _) (by omega) less
  have ot := fun j (hj : j ∈ children (M.take p) i) k (h : k ∈ children (M.take p) j) =>
    f.ot k ((xi.trans (mem_children hj).1).trans (mem_children h).1) (mem_children h).2
  have new := fun j k (h : k ∈ children M j) => hg.ot_o k (mem_children h).2
  have big : bumpTerm (M.take p) ρ i j < bumpTerm M (valuation M) i j := by
    have shape := eq
    rw [col_take M (by omega),bump_take M (by omega)] at shape
    unfold bumpTerm
    rw [if_pos eq,if_pos shape]
    apply omega_lt_omega (isOT_sumN _ (List.forall_mem_map.mpr (ot j ch)))
      (isOT_sumN _ (List.forall_mem_map.mpr (new j)))
    exact StrictTake.kids_step (ot j ch) (new j) (B:=[]) (by simp) last
      (fun k hk => (step j ch eq k hk).upper) inc [] (by simp)
  have next := fun j (_ : j ∈ children M i) => isOT_bumpTerm hg i j
  apply omega_lt_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr (fun _ h => f.term xi h)⟩))
    (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr next⟩))
  apply StrictTake.kids_step (fun _ h => f.term xi h) next (B:=[]) (by simp) row _ big [one] (by simp [isOT_one])
  intro a ha
  unfold bumpTerm
  split
  · next e =>
      have al := (mem_children ha).2
      rw [List.length_take] at al
      have shape := e
      rw [col_take M (by omega),bump_take M (by omega)] at shape
      rw [if_pos shape]
      exact omega_le_omega (isOT_sumN _ (List.forall_mem_map.mpr (ot a ha)))
        (isOT_sumN _ (List.forall_mem_map.mpr (new a)))
        (map_sum_le (ot a ha) (new a) (fun k hk => (step a ha e k hk).upper))
  exact z_le _


#print axioms Revalue.weight
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

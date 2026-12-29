import Inverse.VaultReturnPastBlocks

/-! # An increase in a completed weight occurs at its final grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt

theorem final_difference {β : Type} {L : List Nat} {R S : Nat → β} {a : Nat}
    (ord : L.Pairwise (· < ·))
    (mem : a ∈ L) (diff : R a ≠ S a)
    (last : ∀ c ∈ L, R c ≠ S c → ∃ A, L = A ++ [c])
    {g : β → β → Prop} (gt : g (R a) (S a)) :
    Leads g (L.map R) (L.map S) := by
  obtain ⟨A,rfl⟩ := last _ mem diff
  have fix : A.map R = A.map S := by
    apply List.map_congr_left
    intro c hc
    by_contra ne
    obtain ⟨B,eq⟩ := last c (List.mem_append_left _ hc) ne
    have ca : c = a := by simpa using congrArg List.getLast? eq.symm
    exact ca.not_lt ((List.pairwise_append.mp ord).2.2 _ hc _ List.mem_cons_self)
  rw [List.map_append,List.map_append,fix,List.map_singleton,List.map_singleton]
  exact ⟨A.map S,R a,[],[S a],rfl,rfl,by simpa using gt⟩

variable {ρ σ τ : Valn}

theorem past_weight_witness (left : Pieces (blocks M ρ i)) (right : Pieces (blocks M σ i))
    (gain : weight (blocks M τ i) < weight (blocks M σ i))
    (le : weight (blocks M ρ i) ≤ weight (blocks M σ i))
    (lower : ∀ j, Under M i j → ∀ k ∈ children M j, τ.o k ≤ ρ.o k)
    (last : ∀ j, Under M i j → ∀ k ∈ children M j, σ.o k < ρ.o k →
       (∃ A, children M i = A ++ [j]) ∧ (∃ B, children M j = B ++ [k])) :
    ∃ j, Under M i j ∧ ∃ k ∈ children M j, τ.o k < σ.o k ∧ ρ.o k ≤ σ.o k := by
  by_contra bad
  have gt (j) (under : Under M i j) (k) (hk : k ∈ children M j) (ne : ρ.o k ≠ σ.o k) :
      σ.o k < ρ.o k := by
    apply lt_of_not_ge
    intro le'
    exact bad ⟨j,under,k,hk,(lower j under k hk).trans_lt (le'.lt_of_ne ne),le'⟩
  have diff : ∃ j, Under M i j ∧ (children M j).map ρ.o ≠ (children M j).map σ.o := by
    by_contra! eq
    apply gain.ne
    apply congrArg weight
    apply List.map_congr_left
    intro j hj
    have under := mem_bumps.mp hj
    have same := eq _ under
    apply List.map_congr_left
    intro k hk
    obtain ⟨D,F,he⟩ := List.append_of_mem hk
    rw [he,List.map_append,List.map_append,List.map_cons,List.map_cons] at same
    have sk := (prefix_slot same (by simp)).2
    exact ((lower _ under _ hk).trans_eq sk).antisymm
      (le_of_not_gt (fun lt => bad ⟨j,under,k,hk,lt,sk.le⟩))
  obtain ⟨j,under,ne⟩ := diff
  have witness (c) (neq : (children M c).map ρ.o ≠ (children M c).map σ.o) :
      ∃ k ∈ children M c, ρ.o k ≠ σ.o k := by
    by_contra! all
    exact neq (List.map_congr_left all)
  obtain ⟨k,hk,nk⟩ := witness j ne
  apply le.not_gt
  apply weight_strict left right
  apply final_difference ((children_sorted M i).filter _) (mem_bumps.mpr under) ne
  · intro c hc neq
    have ub := mem_bumps.mp hc
    obtain ⟨e,he,ne'⟩ := witness c neq
    obtain ⟨A,ea⟩ := (last _ ub _ he (gt _ ub _ he ne')).1
    rw [ea,List.filter_append]
    exact ⟨A.filter (fun v => decide (col M v = bump M i)),by simp [ub.2]⟩
  exact final_difference (children_sorted M j) hk nk
    (fun e he hn => (last _ under _ he (gt _ under _ he hn)).2) (gt _ under _ hk nk)


#print axioms past_weight_witness
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultSeedBehind

/-! # Keep the shared parts of both sums in the subscript formula -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {G : T} (H : Context M P p r q d G rk)
include H


omit H in
theorem Stays.sum {V G : T} (hb : Basis V G) {A : List T} (ha : ∀ x ∈ A, Stays V G x) :
    Stays V G (sumN A) := by
  have ho (x) (hx : x ∈ A) := (ha x hx).1
  have he : A.map (sh V (level V G)) = A := by
    simpa using (List.map_congr_left (l:=A) (f:=sh V (level V G)) (g:=id) (fun x hx => (ha x hx).2))
  exact ⟨isOT_sumN _ ho,by rw [sh_sumN hb.root hb.ot hb.small ho,he]⟩

theorem Context.frozenKids {A : List Nat} (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (hj : j ∈ children M i) (hb : col M j = bump M i)
    (ha : ∀ k ∈ A, k ∈ children M j) :
    Stays ((valuation M).v r) G (sumN (A.map (valuation M).o)) := by
  apply Stays.sum H.basis
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact ⟨H.leftGood.ot_o _ (mem_children (ha _ hk)).2,(H.fixed _ (H.grand hi hh hj hb (ha _ hk))).1⟩

theorem Context.frozenBumps {A : List Nat} (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (ha : ∀ j ∈ A, j ∈ children M i) :
    Stays ((valuation M).v r) G (sumN (one :: A.map (bumpTerm M (valuation M) i))) := by
  apply Stays.sum H.basis
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ⟨rfl,sh_one⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  refine ⟨isOT_bumpTerm H.leftGood _ _,?_⟩
  unfold bumpTerm
  split
  · rename_i he
    have h := H.frozenKids hi hh (ha _ hj) he (fun _ h => h)
    rw [sh_omega H.basis.root H.basis.ot H.small h.1,h.2]
  exact sh_z

theorem Context.sameBumps {A R : List Nat} (hi : Extension.Walk.Branch M r d i)
    (h₂ : entry M 2 i ≠ 0) (ha : children M i = A ++ j :: R) :
    A.map (bumpTerm P (valuation P) i) = A.map (bumpTerm M (valuation M) i) := by
  have hj : j ∈ children M i := by simp [ha]
  have hjq := H.before (hi.under.trans (anc0_of_child hj))
  have hiq := H.before hi.under
  apply List.map_congr_left
  intro e he
  have hem : e ∈ children M i := by simp [ha,he]
  have hej := (sib_order (children_sorted _ _) ha).1 e he
  have heq := hej.trans hjq
  unfold bumpTerm
  simp only [H.toFork.sameBump hiq heq,H.childList heq]
  suffices hh : (children M e).map (valuation P).o = (children M e).map (valuation M).o by rw [hh]
  apply List.map_congr_left
  intro k hk
  exact H.toFork.past hiq hj hem hjq hej h₂ (anc0_of_child hk)
    (H.before ((hi.under.trans (anc0_of_child hem)).trans (anc0_of_child hk)))

#print axioms Context.sameBumps

end Indirect
end Ytosk.Inverse.ThirdRow


import Inverse.VaultSeedBelow

/-! # The accumulator before each call on the path is fixed -/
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


theorem Context.fixed_sum {A : List Nat} (hi : i < M.length)
    (hs : ∀ j ∈ A, Seen M r q j)
    (hh : (i = r ∧ ∀ j ∈ A, level ((valuation M).v r) G < (valuation M).v j) ∨
      (Seen M r q i ∧ (valuation M).v r < (valuation M).v i)) :
    let V := (valuation M).v r
    isOT (acc M i A) = true ∧ sh V (level V G) (acc M i A) = acc M i A := by
  let ρ := valuation M
  let V := ρ.v r
  let S := level V G
  have hv := H.leftGood.ot_v r H.ready.size
  have ho : isOT S = true := isOT_add hv (isOT_omega H.ot)
  have ha := H.leftGood.ot_v _ hi
  have hk (j) (hj : j ∈ A) : j < M.length := (hs j hj).1.2.1.trans (mem_children H.qmem).2
  have ht : ∀ t ∈ A.map ρ.o, Single t := by
    intro t h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact single_o H.ready.cons H.leftGood (hk _ hj)
  have hl (t) (h : t ∈ A.map ρ.o) := (ht t h).1
  have hot := isOT_sumN _ hl
  have hf : sh V S (sumN (A.map ρ.o)) = sumN (A.map ρ.o) := by
    rw [sh_sumN hv ho H.small hl,List.map_map]
    congr 1
    exact List.map_congr_left fun j hj => (H.fixed _ (hs j hj)).1
  refine ⟨isOT_spArg _ _ _ rfl hot,?_⟩
  unfold acc t2B
  rcases hh with ⟨rfl,he⟩|⟨hseen,he⟩
  · have hm : ∀ t ∈ summands (sumN (A.map ρ.o)), S < lev t := by
      intro t ht'
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (summands_sumN_sub ht t ht')
      obtain ⟨y,hy⟩ := o_psi_sub H.ready.cons (hk _ hj)
      unfold ρ
      rw [hy,lev_psi,sf_ot (H.leftGood.ot_v _ (hk _ hj))]
      exact he _ hj
    have heq := sh_spArg hv ho H.small hv le_rfl (b:=z) rfl hot
      (.inr (fun t ht' => (H.small.trans (hm t ht')).ne'))
    rw [shf_self,sh_z,hf] at heq
    exact heq.symm.trans (spArg_level fun t h => ⟨hm t h,H.small.trans (hm t h)⟩)
  have heq := sh_spArg hv ho H.small ha he.le (b:=z) rfl hot (.inl he)
  rw [(H.fixed _ hseen).2 he,sh_z,hf] at heq
  exact heq.symm

theorem Context.fixed_input (hi : Line M r q d i) (hl : rk true i < rk true r) :
    sh ((valuation M).v r) (level ((valuation M).v r) G) (input M i) = input M i :=
  (H.fixed_sum (A:=CL M i) hi.branch.guard.2.2.1 (fun _ => H.kid hi hl) (.inr ⟨hi.seen,H.vis hi hl⟩)).2

#print axioms Context.fixed_input

end Indirect
end Ytosk.Inverse.ThirdRow


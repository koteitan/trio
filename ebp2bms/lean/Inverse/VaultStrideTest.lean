import Inverse.VaultStrideRoute

/-! # Finite checks for moving indices across several parents -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Stride
open Normal (omega_psi omega_ot)

open Socket.Path (spine)

def path (P : Mat) (p : Nat) (ρ : Valn) (k : Nat) :=
  Horizontal.fixed P (spine P) && spine P p && (List.range p).all (test P p ρ (k+2))

def accepts (M : Mat) (r L : Nat) (v w b : T) (ρ : Valn) (k : Nat) :=
  let N := expand M 2
  let P := lower M
  let p := r+L
  let σ := valuation N
  decide (p+1 = M.length) && decide (0 < L) && decide (par M 2 p = some r) &&
    path P p ρ k && spine P 0 && spine P r && moves v w k b && decide (cof b = Cof.omega) &&
    decide (σ.o p = fs (ρ.o p) (natT (k+2))) && decide (σ.v r = v) && decide (σ.v p = w) &&
    decide (ρ.o r = psi v b z) && decide (ρ.o p = psi w b z) &&
    Horizontal.good N σ && decide (ρ.o 0 = evaluate M) &&
    isOT (evaluate M) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 2 p with
  | none => false
  | some r =>
    let σ := valuation (expand M 2)
    let w := σ.v p
    let P := lower M
    match (valuation M).o r with
    | z => false
    | psi _ b _ =>
      (List.range ((summands w).length+1)).any
        (accepts M r (p-r) (σ.v r) w b (Socket.run P p (psi w b z) (2*P.length)))

theorem route_of (hs : standard M) (ht : accepts M r L v w b ρ k = true) : Route M r L ρ k := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,ha⟩,h₀⟩,hm⟩,hu⟩,hb⟩,hx⟩,hv⟩,hw⟩,hy⟩,hz⟩,hg⟩,he⟩,ho⟩,hc⟩ := ht
  have h : Case M r L := ⟨hs,hl,hp,hr⟩
  refine ⟨h,?_,h₀,hm,hx,?_,Horizontal.good_of hg,he,ho,hc⟩
  · simp only [path,Bool.and_eq_true] at ha
    have hN := h.cut (le_refl 2)
    have hh := h.first (le_refl 2)
    exact ⟨by rw [← hh];exact Sibling.take hN.std,
      by rw [← hh,List.length_take,Nat.min_eq_left hN.size],
      by rw [← hh,entry_take _ _ (by omega),hN.zero],ha.1.1,ha.1.2,by omega,ha.2⟩
  intro n
  rw [transport,hv,hw,hy,hz,update hu hb]

theorem found_exact (hs : standard M) (ha : Atomic M) (hh : found M = true) :
    Remaining.At M ∧ ∃ k, ∀ n, Good (expand M (n+2)) ∧
      evaluate (expand M (n+2)) = fs (evaluate M) (natT (k+n+2)) := by
  unfold found at hh
  dsimp only at hh
  split at hh
  · contradiction
  split at hh
  · contradiction
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hh
  have h := route_of hs hk
  exact ⟨h.covers ha,k,fun n => ⟨(h.iterate n).1,h.exact_fs ha n⟩⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (hh : found M = true) :
    Remaining.At M := (found_exact hs ha hh).1

#print axioms found_exact

end Stride
end Ytosk.Inverse.ThirdRow

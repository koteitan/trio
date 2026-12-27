import Inverse.VaultLadderRead

/-! # Checking an expansion along the third row using just two copies -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Horizontal (fixed check)
open Socket.Path (spine)

def accepts (M : Mat) (r d e : Nat) :=
  let N := expand M 2
  let π := spine N
  let ρ := atLimit M N π
  decide (r+1+1 = M.length) && decide (col M r = (d,e,0)) &&
  decide (col M (r+1) = (d+1,e+1,1)) &&
  π 0 && π (r+1) && fixed N π &&
  decide (app (base (ρ.v r)) (natT (offset (ρ.v r))) = ρ.v r) &&
  decide (ρ.o r = top ((valuation N).v r)) &&
  (List.range (r+1)).all (fun i => isOT (ρ.o i)) &&
  (List.range r).all (check N r π ρ) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let r := M.length-2
  accepts M r (entry M 0 r) (entry M 1 r)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r d e = true) :
    Remaining.At M ∧ ∀ n, evaluate (expand M (n+2)) = fs (evaluate M) (natT (offset ((valuation (expand M 2)).v r)+(n+1))) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hb⟩,he⟩,h₀⟩,hp⟩,hf⟩,htl⟩,hv⟩,ho⟩,ht⟩,hc⟩ := h
  have hM : Case M r d e := ⟨hs,hl,hb,he⟩
  have hN : Route M (expand M 2) r (spine (expand M 2)) :=
    ⟨rfl,h₀,hp,hf,htl,hv,fun i hi => List.all_eq_true.mp ho i (List.mem_range.mpr (by omega)),ht⟩
  exact ⟨hM.covers hN ha hc,hM.exact hN ha⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M ∧ ∀ n, evaluate (expand M (n+2)) = fs (evaluate M) (natT (offset ((valuation (expand M 2)).v (M.length-2))+(n+1))) :=
  sound hs ha h

#print axioms found_sound
end Ytosk.Inverse.Ladder

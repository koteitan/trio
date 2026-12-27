import Inverse.VaultJoint

/-! # The subscript of the shared tag controls every earlier child -/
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

namespace Joint
variable {σ : Valn}

def initial (P N : Mat) := sumN ((children P 0).map (cnt N (valuation N) 0))

namespace Side
variable (h : Side N P) (g : Side M P)
include h g

theorem eq (hn : standard N) (hm : standard M)
    (hv : (valuation N).v P.length = (valuation M).v P.length) :
    ∀ i, i < P.length → 0 < i → (valuation N).o i = (valuation M).o i := by
  have hc := consistent hn.1 hn.2
  have hd := consistent hm.1 hm.2
  have hz := e1_of_col (Principal.head (⟨N,hn⟩ : trio.State))
  obtain ⟨rk,hr⟩ := rk_std hn.1 hn.2
  have key : ∀ n i, i < P.length →
      (rk true i ≤ n → 0 < i → (valuation N).o i = (valuation M).o i) ∧
      (rk false i ≤ n → (valuation N).v i = (valuation M).v i) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i hi
      have hi' := hi.trans h.size
      obtain ⟨hvo,hco,hr'⟩ := hr i hi'
      have hvv (hl : rk false i ≤ n) : (valuation N).v i = (valuation M).v i := by
        rw [(hc i hi').2,(hd i (hi.trans g.size)).2,← h.same_v g (ρ:=valuation M) hz hi]
        apply vRhs_congr
        · intro m h₁ he
          have := (hr' h₁).1 m he
          exact (ih _ (by omega) m ((par_lt _ _ _ _ he).trans hi)).2 (Nat.le_refl _)
        · intro j h₁ h₂ he
          have := (hr' h₁).2.1 h₂ j he
          have hj : j < P.length+1 := by
            rw [h.upgrade hi] at he
            have hh := upg_lt (M:=P ++ [(1,1,1)]) (by simp;omega : i < _) he
            simpa using hh
          rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hj
          · exact hv
          exact (ih _ (by omega) j hj).2 (Nat.le_refl _)
        · intro j hj h₁ h₂ hb t ht
          have := (hr' h₁).2.2 h₂ j hj hb t ht
          have hi0 : 0 < i := by
            by_contra! hh
            exact h₁ (by rw [Nat.eq_zero_of_le_zero hh];exact hz)
          have hj0 := hi0.trans (mem_children hj).1
          have ht' := h.child (h.child hi hi0 hj) hj0 ht
          exact (ih _ (by omega) t ht').1 (Nat.le_refl _) (hj0.trans (mem_children ht).1)
      refine ⟨fun hl hi0 => ?_,hvv⟩
      rw [(hc i hi').1,(hd i (hi.trans g.size)).1,← h.same_o g (ρ:=valuation M) hi hi0]
      apply oRhs_congr
      · exact hvv (by omega)
      intro j hj h₁ h₂
      have := hco j hj h₁ h₂
      exact (ih _ (by omega) j (h.child hi hi0 hj)).1 (Nat.le_refl _) (hi0.trans (mem_children hj).1)
  exact fun i hi => (key _ i hi).1 le_rfl

theorem initial_eq (hn : standard N) (hm : standard M)
    (hv : (valuation N).v P.length = (valuation M).v P.length) : initial P N = initial P M := by
  apply congrArg sumN
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj₀,hj₁⟩ := mem_children hj
  rw [h.term g h.pos hj₁ hj₀,cnt,cnt,h.eq g hn hm hv j hj₁ hj₀]
end Side
#print axioms Side.initial_eq
end Joint
end Projection
end Ytosk.Inverse.Incline

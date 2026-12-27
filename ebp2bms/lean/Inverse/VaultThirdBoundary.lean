import Inverse.VaultThirdBlock

/-! # Evaluation between two boundaries with the initial subscript held fixed -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Block

def run (M P : Mat) (r p : Nat) (v x : T) : Nat → Valn
  | 0 => ⟨fun _ => z, fun _ => z⟩
  | m+1 =>
    let σ := run M P r p v x m
    ⟨fun i => if i = p then x else oRhs P σ i,
     fun i => if i < r then (valuation M).v i else if i = r then v else vRhs P σ i⟩

structure Boundary (M P : Mat) (r p : Nat) (σ : Valn) : Prop where
  earlier : ∀ i j, r < i → i < P.length → j < r → (par P 1 i = some j ∨ upg P i = some j) →
    σ.v j = (valuation M).v j
  out : ∀ i, r ≤ i → i < p → i < P.length → σ.o i = oRhs P σ i
  sub : ∀ i, r < i → i ≤ p → i < P.length → σ.v i = vRhs P σ i
  kids : ∀ i j, i < p → j ∈ children P i → j ≤ p
  terminal : p < P.length → entry P 2 p = 0 ∧ ∀ j, upg P p = some j → j < p

namespace Boundary
variable (h : Boundary M P r p σ)
include h

theorem agrees (hr : Rk P rk) (hi : r ≤ i) (hi' : i ≤ p) (hi'' : i < P.length)
    (m t : Nat) (hx : p < P.length → rk true p < t → x = σ.o p) :
    (rk true i < min m t → (run M P r p (σ.v r) x m).o i = σ.o i) ∧
    (rk false i < min m t → (run M P r p (σ.v r) x m).v i = σ.v i) := by
  induction m generalizing i with
  | zero => constructor <;> intro <;> omega
  | succ m ih =>
    obtain ⟨hvo,ho,hv⟩ := hr i hi''
    constructor
    · intro ht
      simp only [run]
      split
      · subst i;exact hx hi'' (by omega)
      next hn =>
        have hl := hi'.lt_of_ne hn
        rw [h.out _ hi hl hi'']
        apply oRhs_congr ((ih hi hi' hi'').2 (by omega))
        intro j hj h₁ h₂
        have := ho _ hj h₁ h₂
        exact (ih (hi.trans (mem_children hj).1.le) (h.kids _ _ hl hj) (mem_children hj).2).1
          (by omega)
    intro ht
    simp only [run,if_neg (Nat.not_lt_of_ge hi)]
    split
    · subst i;rfl
    next hn =>
      have hri : r < i := hi.lt_of_ne (Ne.symm hn)
      rw [h.sub _ hri hi' hi'']
      have target (j) (hj : par P 1 i = some j ∨ upg P i = some j)
          (hl : j < P.length) (hp : j ≤ p) (ht' : rk false j < min m t) :
          (run M P r p (σ.v r) x m).v j = σ.v j := by
        rcases lt_or_ge j r with he|he
        · rw [h.earlier i j hri hi'' he hj]
          cases m with
          | zero => omega
          | succ m => simp only [run,if_pos he]
        exact (ih he hp hl).2 ht'
      apply vRhs_congr
      · intro j h₁ hp
        have := (hv h₁).1 _ hp
        have hh := par_lt _ _ _ _ hp
        exact target j (.inl hp) (by omega) (by omega) (by omega)
      · intro j h₁ h₂ hp
        have := (hv h₁).2.1 h₂ j hp
        have hh : j ≤ p := by
          rcases hi'.eq_or_lt with rfl|hi
          · exact ((h.terminal hi'').2 j hp).le
          have := upg_le hp;omega
        exact target j (.inr hp) (upg_lt hi'' hp) hh (by omega)
      intro j hj h₁ h₂ hb k hk
      have := (hv h₁).2.2 h₂ j hj hb k hk
      have hl := hi'.lt_of_ne (by rintro rfl;exact h₂ (h.terminal hi'').1)
      have hj' := (h.kids _ _ hl hj).lt_of_ne (by
        rintro rfl
        have hz := (h.terminal (mem_children hj).2).1
        rw [e2_of_col hb] at hz;contradiction)
      have hk' := (mem_children hj).1.trans (mem_children hk).1
      exact (ih (hi.trans hk'.le) (h.kids _ _ hj' hk) (mem_children hk).2).1 (by omega)

theorem read (hs : standard P) (hl : r < P.length) (hp : r < p)
    (hx : p < P.length → x = σ.o p) :
    (run M P r p (σ.v r) x (2*P.length)).o r = σ.o r := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨q,hq,hm⟩ := compress_rank hr
  exact (h.agrees hq le_rfl hp.le hl _ (2*P.length) (fun e _ => hx e)).1
    (by rw [min_self];exact hm r hl true)

theorem advance (hs : standard P) (hl : p < P.length) (hp : r < p) :
    (run M P r p (σ.v r) z (2*P.length)).v p = σ.v p := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨q,hq,hm⟩ := compress_rank hr
  exact (h.agrees hq hp.le le_rfl hl _ (q true p) (by intros;omega)).2
    (lt_min (hm p hl false) (hq p hl).1)

#print axioms read
#print axioms advance
end Boundary
end Block
end Ytosk.Inverse.ThirdRow

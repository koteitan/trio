import Inverse.VaultFlatCount

/-! # Comparing evaluations when a child may be used several times -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Weighted
variable {W : Nat → List Nat} {R : Nat → Nat → Nat → Prop} {l l' : List Nat}

def bumpAt (P : Mat) (W : Nat → List Nat) (ρ : Valn) (i j : Nat) :=
  if col P j = bump P i then omega (sumN ((W j).map ρ.o)) else z

def rhs (P : Mat) (W : Nat → List Nat) (ρ : Valn) (i : Nat) :=
  if entry P 1 i = 0 then z
  else if entry P 2 i = 0 then
    sf (add (vOpt ρ (par P 1 i)) (match upg P i with
      | some j => last (ρ.v j)
      | none => one))
  else sf (add (vOpt ρ (par P 1 i)) (omega (sumN (one :: (W i).map (bumpAt P W ρ i)))))

def run (P : Mat) (W : Nat → List Nat) : Nat → Valn
  | 0 => ⟨fun _ => z,fun _ => z⟩
  | n+1 =>
    let ρ := run P W n
    ⟨fun i => sf (psi (ρ.v i) (sumN ((W i).map (cnt P ρ i))) z),rhs P W ρ⟩

def Pair (N P : Mat) (R : Nat → Nat → Nat → Prop) (m i j a b : Nat) : Prop :=
  R m a b ∧ (Counted N i a ↔ Counted P j b) ∧ (col N a = bump N i ↔ col P b = bump P j)

structure Match (N P : Mat) (W : Nat → List Nat) (R : Nat → Nat → Nat → Prop)
    (rk : Bool → Nat → Nat) : Prop where
  down : ∀ m k i j, R m i j → k ≤ m → R k i j
  columns : ∀ m i j, R m i j → col N i = col P j
  kids : ∀ m i j, R m i j → List.Forall₂ (Pair N P R m i j) (children N i) (W j)
  parent : ∀ m i j, R m i j → Option.Rel (R m) (par N 1 i) (par P 1 j)
  upgrade : ∀ i j, R (rk false i) i j →
    Option.Rel (fun a b => R (rk false a) a b) (upg N i) (upg P j)

theorem maps {F G : Nat → T} {A : Nat → Nat → Prop} (h : List.Forall₂ A l l')
    (he : ∀ i ∈ l, ∀ j, A i j → F i = G j) : l.map F = l'.map G := by
  induction h with
  | nil => rfl
  | @cons a b l l' hab _ ih =>
    rw [List.map_cons,List.map_cons,he a (by simp) b hab,
      ih (fun i hi => he i (by simp [hi]))]

namespace Match
variable (h : Match N P W R rk) (hr : Rk N rk) (hc : Cons N σ)
include h hr hc

theorem agrees (n : Nat) (hi : i < N.length) :
    (∀ j, R (rk true i) i j → rk true i < n → σ.o i = (run P W n).o j) ∧
    (∀ j, R (rk false i) i j → rk false i < n → σ.v i = (run P W n).v j) := by
  induction n generalizing i with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    obtain ⟨hvo,ho,hv⟩ := hr i hi
    constructor
    · intro j hj ht
      rw [(hc i hi).1,oRhs]
      simp only [run]
      rw [(ih hi).2 j (h.down _ _ _ _ hj hvo.le) (by omega)]
      congr 3
      apply maps (h.kids _ _ _ hj)
      rintro a ha b ⟨hab,he,_⟩
      by_cases hd : Counted N i a
      · have ht' := ho a ha hd.1 hd.2
        exact cnt_eq_of he ((ih (mem_children ha).2).1 b (h.down _ _ _ _ hab ht'.le) (by omega))
      classical
      rw [cnt_eq_ite,cnt_eq_ite,if_neg hd,if_neg (mt he.mpr hd)]
    intro j hj ht
    have he := h.columns _ _ _ hj
    have h₁ : entry N 1 i = entry P 1 j := congrArg (fun t => t.2.1) he
    have h₂ : entry N 2 i = entry P 2 j := congrArg (fun t => t.2.2) he
    rw [(hc i hi).2,vRhs]
    simp only [run,rhs,← h₁,← h₂]
    split
    · rfl
    next h₀ =>
      have hp : vOpt σ (par N 1 i) = vOpt (run P W n) (par P 1 j) := by
        have hh := h.parent _ _ _ hj
        generalize ha : par N 1 i = u at hh ⊢
        generalize par P 1 j = v at hh ⊢
        cases hh with
        | none => rfl
        | some hab =>
          have hy := (hv h₀).1 _ ha
          exact (ih ((par_lt _ _ _ _ ha).trans hi)).2 _ (h.down _ _ _ _ hab hy.le) (by omega)
      rw [hp]
      split
      · rename_i h₃
        have hh := h.upgrade _ _ hj
        generalize ha : upg N i = u at hh ⊢
        generalize upg P j = v at hh ⊢
        cases hh with
        | none => rfl
        | some hab =>
          have hy := (hv h₀).2.1 h₃ _ ha
          simp only [(ih (upg_lt hi ha)).2 _ hab (by omega)]
      next h₃ =>
        have hx : (children N i).map (bumpTerm N σ i) = (W j).map (bumpAt P W (run P W n) j) := by
          apply maps (h.kids _ _ _ hj)
          rintro a ha b ⟨hab,_,heq⟩
          unfold bumpTerm bumpAt
          simp only [← heq]
          split
          · rename_i hb
            congr 2
            apply maps (h.kids _ _ _ hab)
            rintro c hc' d ⟨hcd,_,_⟩
            have hy := (hv h₀).2.2 h₃ a ha hb c hc'
            exact (ih (mem_children hc').2).1 d (h.down _ _ _ _ hcd hy.le) (by omega)
          rfl
        rw [hx]
#print axioms agrees
end Match
end Weighted
end Ytosk.Inverse.Horizontal

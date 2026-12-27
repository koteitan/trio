import Inverse.VaultRouteGap

/-! # Reading a one-column extension from the shorter matrix
The long matrix need not satisfy Good3. The smaller one supplies the standard
outputs needed to ignore zero contributions in the comparison of the two sums.
-/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

structure Data (M : Mat) (p : Nat) : Prop where
  std : standard M
  len : p+1 = M.length
  pre : Good3 (M.take p) (valuation (M.take p))

namespace Data
variable (h : Data M p)
include h

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem agree (hi : i < p) :
    (¬ ChgX M p true i → (valuation M).o i = (valuation (M.take p)).o i) ∧
    (¬ ChgX M p false i → (valuation M).v i = (valuation (M.take p)).v i) := by
  let N := M.take p
  let σ := valuation N
  let τ : Valn := ⟨fun j => if j < p then σ.o j else z,σ.v⟩
  have hl := h.len
  have hn : N.length = p := lenT hl
  have hs := Sibling.take (i:=p) h.std
  have hc : Cons N σ := consistent hs.1 hs.2
  have ht : Cons N τ := by
    intro j hj
    have hj' : j < p := by omega
    constructor
    · change (if j < p then σ.o j else z) = _
      rw [if_pos hj',(hc j hj).1]
      exact oRhs_congr rfl fun c he _ _ => (if_pos (show c < p by have := (mem_children he).2;omega)).symm
    · change σ.v j = _
      rw [(hc j hj).2]
      exact vRhs_congr (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ _ c he => (if_pos (show c < p by have := (mem_children he).2;omega)).symm)
  have hot (j) (_ : j < M.length) : isOT (τ.o j) = true := by
    change isOT (if j < p then σ.o j else z) = true
    split
    · exact h.pre.ot_o _ (by rw [lenT hl];assumption)
    rfl
  obtain ⟨_,hr⟩ := rk_std h.std.1 h.std.2
  let E := fun b j => p ≤ j ∨ ChgX M p b j
  have off {j} (hj : j < M.length) (hh : ¬ ChgX M p true j) : ¬ E true j := by
    rintro (he|he)
    · exact hh (by rw [show j=p by omega];exact .leaf)
    exact hh he
  have key : (¬ E true i → (valuation M).o i = τ.o i) ∧
      (¬ E false i → (valuation M).v i = τ.v i) := by
    refine cons_agree E (consistent h.std.1 h.std.2) hr ?_ ?_ ?_ ?_ i (by omega)
    · intro j _ he
      have hj := lt_of_not_ge (fun h' => he (.inl h'))
      rw [(ht j (by omega)).1,oRhs_take_off hl hot (fun h' => he (.inr h'))]
    · intro j _ he
      have hj := lt_of_not_ge (fun h' => he (.inl h'))
      rw [(ht j (by omega)).2,vRhs_take_off hl hot hj (fun h' => he (.inr h'))]
    · intro j _ he
      refine ⟨fun h' => he (h'.imp_right ChgX.ov),fun c hc hv =>
        off (mem_children hc).2 (fun hd => he (.inr (.ochild hc hv.1 hv.2 hd)))⟩
    · intro j hj he he₁
      have hj' := lt_of_not_ge (fun h' => he (.inl h'))
      refine ⟨fun m hm => ?_,fun h₂ k hk => ?_,fun h₂ a ha hb k hk =>
        off (mem_children hk).2 (fun hd => he (.inr (.vbump he₁ h₂ ha hb hk hd)))⟩
      · have := par_lt _ _ _ _ hm
        exact fun hh => he (hh.imp (by omega) (.vpar he₁ hm))
      · rintro (hu|hu)
        · have := upg_lt hj hk
          obtain ⟨_,_,_,_,hh⟩ := upg_spec hk
          have hh' : j = p-1 := by rcases hh with hh|⟨_,hh⟩ <;> omega
          apply he;right;rw [hh'];apply ChgX.supg
          rw [← hh',hk];simp
        exact he (.inr (.vupg he₁ h₂ hk hu))
  refine ⟨fun he => ?_,fun he => key.2 (not_or.mpr ⟨hi.not_ge,he⟩)⟩
  exact (key.1 (not_or.mpr ⟨hi.not_ge,he⟩)).trans (if_pos hi)

#print axioms agree
end Data
end Ytosk.Inverse.Extension

import Inverse.VaultSeedNoFixed

/-! # Matching final subscripts are sufficient to synchronize both normalizations -/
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

variable {V G X Y B D : T}

def Tail (V G D X Y : T) :=
  Route V G X Y ∧ ∃ C t u x y, X = app C (psi t x z) ∧ Y = app C (psi u y z) ∧
    (t = u ∨ (t ≤ D ∧ u ≤ D) ∨ ∀ a, V < a → isOT a = true → shf V (level V G) a = a → (a < t ↔ a < u))

theorem Tail.enclose (h : Tail V G D X Y) (hv : V < s) (hf : shf V (level V G) s = s)
    (hB : sh V (level V G) (app B (psi s X z)) = app B (psi s X z)) :
    Tail V G D (app B (psi s X z)) (app B (psi s Y z)) := by
  exact ⟨prepend (.arg hv hf h.1) hB,B,s,s,X,Y,rfl,rfl,.inl rfl⟩

theorem Tail.frames (h : Tail V G D X Y) (hs : D ≤ s) (hv : V < s)
    (hf : shf V (level V G) s = s)
    (ho : isOT (psi s X z) = true) (ho' : isOT (psi s Y z) = true) :
    (H s X = X ∧ H s Y = Y) ∨
      ∃ C, H s X = app C (psi s X z) ∧ H s Y = app C (psi s Y z) := by
  obtain ⟨_,C,t,u,x,y,rfl,rfl,hh⟩ := h
  let θ := psi (succ s) z z
  have eq (t x : T) : (¬ psi t x z < θ) ↔ s < t := by
    rw [← not_le (a:=t) (b:=s)]
    apply not_congr
    unfold θ
    rw [psi_lt_psi_z_iff]
    simp only [lt_succ_iff]
    exact ⟨fun h => h.elim id (fun he => (T.not_lt_z _ he.2).elim),Or.inl⟩
  have ht : s < t ↔ s < u := by
    rcases hh with rfl|⟨ht,hu⟩|he
    · rfl
    · exact iff_of_false (ht.trans hs).not_gt (hu.trans hs).not_gt
    exact he s hv (isOT_sub ho) hf
  have hn (a t x : T) : app a (psi t x z) ≠ z := by cases a <;> simp [app]
  rw [H_eq ho,H_eq ho',split_app_single,split_app_single]
  have eq' (t x : T) : (¬ lt (psi t x z) θ = true) ↔ s < t := eq t x
  simp only [show psi (succ s) z z = θ from rfl,eq',ht]
  split
  · left;simp
  right
  exact ⟨_,by rw [if_neg (hn _ _ _)],by rw [if_neg (hn _ _ _)]⟩

#print axioms Tail.frames

end Indirect
end Ytosk.Inverse.ThirdRow


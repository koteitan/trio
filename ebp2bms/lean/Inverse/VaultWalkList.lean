import Inverse.VaultWalkSplit

/-! # Induction along the list of counted children -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

def Pairs (M : Mat) (p i : Nat) :=
  ∀ A a j C, CL M i = A ++ a::j::C → Candidate M p i j C →
    (j ∈ CL (M.take p) i → (valuation (M.take p)).o j < (valuation M).o j) →
    (valuation M).o j ≤ (valuation M).o a

def Clear (M : Mat) (p i : Nat) :=
  ∀ A j x y, Risk M p i A j x y → InIndex M p i j x ∨ InArgument M p i j x y → False

theorem walk (h : Ready M ρ rk i) (hd : ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hf : ∀ A j, Frame M ρ i A j → Bound ρ i A j) : Holds M ρ i := by
  refine ⟨hd,?_⟩
  have base : ∀ A C, CL M i = A ++ C → isOT (psi (ρ.v i) (t2B (ρ.v i) ρ A) z) = true := by
    intro A
    induction A using List.reverseRecOn with
    | nil => exact fun _ _ => isOT_psi_zz (h.sub i h.size (h.rank _ h.size).1)
    | append_singleton A j ih =>
      intro C he
      rw [List.append_assoc,List.singleton_append] at he
      have hj : j ∈ CL M i := by simp [he]
      have hm := (h.child hj).2.2
      obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hj)).2
      rw [sf_ot (h.child hj).2.1] at hy
      rw [hy] at hm
      have hb := before_step h he hd hy
      have hpre := ih _ he
      rw [hb.1]
      apply safe_step hpre hm hb.2
      intro hs
      have hw := hf A j ⟨hd,hpre,_,he⟩ y hy hs
      exact ⟨hw.1,fun _ => hw.2⟩
  exact fun A j C he => hf A j ⟨hd,base A _ he,C,he⟩


open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


theorem ordered (ht : Pairs M p i) : ((CL M i).map (valuation M).o).Pairwise (fun a b => b ≤ a) := by
  apply Data.neighbors
  intro A a j C he
  have ha : a ∈ CL M i := by simp [he]
  have hj : j ∈ CL M i := by simp [he]
  have hs := cl_sorted M i
  rw [he] at hs
  have haj := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 j (by simp)
  by_cases hl : j = p
  · subst j;exact h.leaf_pair H.std H.len hj ha haj
  by_contra! hh
  have hgt := H.increased ha hj haj hh
  have he' : CL M i = (A ++ [a]) ++ j::C := by rw [he];simp
  exact hh.not_ge (ht _ _ _ _ he (H.candidate he' hl (fun hn => (hgt hn.1).ne hn.2)) hgt)

theorem holds (ho : Valid (M.take p)) (hh : Earlier M (valuation M) rk i)
    (hp : Pairs M p i) (hc : Clear M p i) : Holds M (valuation M) i := by
  apply walk h (ordered H h hp)
  intro A j hf y hy hs
  have key (x) (hx : x ∈ comps ((valuation M).v i) y ∨ x ∈ comps ((valuation M).v i) ((valuation M).v j)) :
      x ≤ LimitAt (valuation M) i A j y := by
    by_contra! hl
    have hr := risk H h hh ho hf hy hs hx hl
    exact hc _ _ _ _ hr (split_risk H h hh ho hr hx)
  exact ⟨fun x hx => key x (.inl hx),fun x hx => key x (.inr hx)⟩

#print axioms holds
end Walk
end Ytosk.Inverse.Extension

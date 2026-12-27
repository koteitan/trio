import Inverse.VaultExtensionFrames

/-! # Induction on the call order discharges the subscript and output obligations -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Sound (M : Mat) := Good3 M (valuation M) ∧ FrameOT M (valuation M)

structure Ready (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i : Nat) : Prop where
  cons : Cons M ρ
  rank : Rk M rk
  size : i < M.length
  sub : ∀ d, d < M.length → rk false d < rk true i → isOT (ρ.v d) = true
  out : ∀ d, d < M.length → rk true d < rk true i → isOT (ρ.o d) = true

theorem ready_induction (hC : Cons M ρ) (hr : Rk M rk)
    (h : ∀ i, Ready M ρ rk i → Parent M ρ i) :
    Good3 M ρ ∧ FrameOT M ρ := by
  have key : ∀ K i, i < M.length →
      (rk false i ≤ K → isOT (ρ.v i) = true) ∧ (rk true i ≤ K → isOT (ρ.o i) = true) := by
    intro K
    induction K using Nat.strongRecOn with
    | _ K ih =>
      intro i hi
      obtain ⟨hvi,hci,hRr⟩ := hr i hi
      constructor
      · intro hK
        have hV : entry M 1 i ≠ 0 → isOT (vOpt ρ (par M 1 i)) = true := by
          intro h1
          cases hpm : par M 1 i with
          | none => rfl
          | some m =>
            exact (ih (rk false m) (by have := (hRr h1).1 m hpm;omega) m
              (by have := par_lt M 1 i m hpm;omega)).1 (le_refl _)
        rw [(hC i hi).2]
        unfold vRhs
        split_ifs with h1 h2
        · rfl
        · cases hu : upg M i with
          | none =>
            have h' : isOT (add (vOpt ρ (par M 1 i)) one) = true := isOT_add (hV h1) rfl
            change isOT (sf (add (vOpt ρ (par M 1 i)) one)) = true
            rw [sf_ot h'];exact h'
          | some k =>
            have hk := (ih (rk false k) (by have := (hRr h1).2.1 h2 k hu;omega) k
              (upg_lt hi hu)).1 le_rfl
            have h' := isOT_add (hV h1) (isOT_last hk)
            change isOT (sf (add (vOpt ρ (par M 1 i)) (last (ρ.v k)))) = true
            rw [sf_ot h'];exact h'
        have hB : isOT (omega (sumN (one :: (children M i).map (bumpTerm M ρ i)))) = true := by
          apply isOT_omega
          apply isOT_sumN
          intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · rfl
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
          unfold bumpTerm
          split
          · rename_i hb
            apply isOT_omega;apply isOT_sumN
            intro t' ht'
            obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
            have hlt := (hRr h1).2.2 h2 j hj hb k hk
            exact (ih (rk true k) (by omega) k (mem_children hk).2).2 le_rfl
          rfl
        rw [sf_ot (isOT_add (hV h1) hB)];exact isOT_add (hV h1) hB
      intro hK
      have hv := (ih (rk false i) (by omega) i hi).1 le_rfl
      have hc : ∀ c ∈ CL M i, Single (ρ.o c) := by
        intro c hh
        have hj := cl_mem_children hh
        have hj' := (mem_children hj).2
        have ht : Counted M i c := of_decide_eq_true (List.mem_filter.mp hh).2
        have hlt := hci c hj ht.1 ht.2
        exact ⟨(ih (rk true c) (by omega) c hj').2 le_rfl,o_psi_form hC hj'⟩
      have hp := h i ⟨hC,hr,hi,fun d hd hl => (ih (rk false d) (by omega) d hd).1 le_rfl,
        fun d hd hl => (ih (rk true d) (by omega) d hd).2 le_rfl⟩
      rw [o_cl_loc hC hi hv hc hp.2]
      exact local_frames hp hv hc _ [] (List.append_nil _).symm
  have hp (i) (hi : i < M.length) : Parent M ρ i :=
    h i ⟨hC,hr,hi,fun d hd _ => (key _ d hd).1 le_rfl,fun d hd _ => (key _ d hd).2 le_rfl⟩
  have hg : Good3 M ρ :=
    ⟨fun i hi => (key _ i hi).2 le_rfl,fun i hi => (key _ i hi).1 le_rfl,
      fun i hi => by rw [cvals_eq_mapC hC];exact (hp i hi).2⟩
  refine ⟨hg,fun i hi A c R hh => ?_⟩
  exact local_frames (hp i hi) (hg.ot_v _ hi)
    (fun d hd => single_o hC hg (mem_children (cl_mem_children hd)).2) _ _ hh

theorem sound_iff (hs : standard M) :
    Sound M ↔ Edges M (valuation M) ∧ Ordered M (valuation M) := by
  obtain ⟨_,hr⟩ := rk_std hs.1 hs.2
  have hc := consistent hs.1 hs.2
  exact ⟨fun h => edges_of hc h.1 h.2,fun h => ready_induction hc hr (fun i _ => ⟨h.1 i,h.2 i⟩)⟩

#print axioms sound_iff
end Ytosk.Inverse.Extension

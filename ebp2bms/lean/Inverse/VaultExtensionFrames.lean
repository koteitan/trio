import Inverse.VaultExtensionEdges

/-! # Evaluating a parent from left to right using the local edge inequalities -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Ordered (M : Mat) (ρ : Valn) :=
  ∀ i, ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a)

theorem append_step {A : List Nat} (ht : ∀ d ∈ A ++ [j], Single (ρ.o d))
    (hd : ((A ++ [j]).map ρ.o).Pairwise (fun a b => b ≤ a))
    (ho : ρ.o j = psi s y z) :
    t2B v ρ (A ++ [j]) = step v (t2B v ρ A) s y z ∧
      ∀ q ∈ summands (t2B v ρ A), psi s y z ≤ q := by
  have hs : ∀ t ∈ A.map ρ.o ++ [ρ.o j], Single t := by
    rw [← List.map_singleton,← List.map_append]
    intro t ht'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht'
    exact ht d hd
  rw [List.map_append,List.map_singleton] at hd
  have hh := sumN_dec (A.map ρ.o) (fun t hm => hs t (List.mem_append_left _ hm))
    (List.pairwise_append.mp hd).1
  constructor
  · unfold t2B
    rw [List.map_append,List.map_singleton,sumN_append_dec hs hd,sumN_singleton (ht j (by simp)),
      spArg_app,ho,spArg_single]
  apply spArg_summands_ge ⟨s,y,rfl⟩ _ _ hh.1
  · rw [hh.2,← ho]
    exact fun q hq => (List.pairwise_append.mp hd).2.2 _ hq _ (by simp)
  simp [summands]

def Parent (M : Mat) (ρ : Valn) (i : Nat) :=
  (∀ A j C, CL M i = A ++ j::C → Edge ρ i A j) ∧
    ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a)

theorem local_frames (hp : Parent M ρ i)
    (hv : isOT (ρ.v i) = true) (hc : ∀ j ∈ CL M i, Single (ρ.o j))
    (A C : List Nat) (ha : CL M i = A ++ C) :
    isOT (psi (ρ.v i) (t2B (ρ.v i) ρ A) z) = true := by
  induction A using List.reverseRecOn generalizing C with
  | nil => exact isOT_psi_zz hv
  | append_singleton A j ih =>
    have hs : ∀ d ∈ A ++ [j], Single (ρ.o d) :=
      fun d hh => hc _ (by rw [ha];exact List.mem_append_left _ hh)
    have hm := hp.2
    rw [ha,List.map_append] at hm
    obtain ⟨hot,⟨s,y,ho⟩⟩ := hs j (by simp)
    have hx := append_step (v:=ρ.v i) hs (List.pairwise_append.mp hm).1 ho
    rw [List.append_assoc,List.singleton_append] at ha
    rw [hx.1]
    rw [ho] at hot
    exact safe_step (ih _ ha) hot hx.2 (hp.1 A j C ha s y ho)

theorem edges_of (hC : Cons M ρ) (hg : Good3 M ρ) (hf : FrameOT M ρ) :
    Edges M ρ ∧ Ordered M ρ := by
  have hd : Ordered M ρ := by
    intro i
    by_cases hi : i < M.length
    · exact (cl_vals hC hg hi).2
    have hh : CL M i = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
      obtain ⟨_,_⟩ := mem_children (cl_mem_children hc)
      omega
    simp [hh]
  refine ⟨?_,hd⟩
  intro i A j C he s y ho
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨hij,hjl⟩ := mem_children (cl_mem_children hj)
  have hi := hij.trans hjl
  rw [List.append_cons] at he
  have hm := hd i
  rw [he,List.map_append] at hm
  have hs : ∀ d ∈ A ++ [j], Single (ρ.o d) := fun d hh =>
    single_o hC hg (mem_children (cl_mem_children
      (show d ∈ CL M i by rw [he];exact List.mem_append_left _ hh))).2
  apply safe_of (by rw [← ho];exact hg.ot_o j hjl)
  rw [← (append_step hs (List.pairwise_append.mp hm).1 ho).1]
  cases C with
  | nil =>
    rw [List.append_nil] at he
    have hh := hg.ot_o _ hi
    rw [o_cl_eq hC hg hi,he] at hh
    exact hh
  | cons c C => exact hf i hi _ c C he

#print axioms local_frames
#print axioms edges_of
end Ytosk.Inverse.Extension

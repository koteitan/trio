import Inverse.CanopyAssembly

/-! # A computable inverse on sums of psi_omega(Omega_omega + x) -/
namespace Ytosk.Inverse.Canopy
open T Forest
open Stack (Tree)
open Groups (liftBy)
open Principal (standard)
open Googology.Notation.ExBuchholz
variable {x y : T} {L K : List T} {M N : Mat}

def bits (x : T) := (Arch.segment.run? (writeTerm x)).getD []
def pairs (L : List T) : Mountain.Cargo := L.map fun x => (bits x,x)
def output (L : List T) := trunk (pairs L)
def body : List T → T
  | [] => z
  | x :: xs => psi wT (psi wT z x) (body xs)
def input (L : List T) := psi z (body L) z

def Valid (L : List T) := L ≠ [] ∧
  (∀ x ∈ L, isOT x = true ∧ x ≠ z ∧ x ≤ Arch.ceiling) ∧
  L.Pairwise (fun x y => y ≤ x)

theorem bits_tree (ho : isOT x = true) (hl : x ≤ Arch.ceiling) : Tree (bits x) x := by
  have hh : x ≤ evaluate Arch.summit.1 := hl.trans_eq Arch.summit_tree.eval.symm
  obtain ⟨B,hb,hv⟩ := Arch.segment.descend x ho Arch.summit .refl hh
  have he : Arch.segment.run? (writeTerm x) = some B.1 := by
    refine Arch.segment.run_iff.mpr ⟨⟨_,rfl,hb⟩,?_⟩
    rw [read_write];exact hv
  rw [bits,he,Option.getD_some]
  have ht := Arch.summit_tree.path Arch.summit rfl hb
  unfold Certified at ht
  rw [val_unique (evaluate_val B.2.1 B.2.2) hv] at ht
  exact ht

theorem target_pairs (L : List T) : target (pairs L) = input L := by
  have he : total (pairs L) = body L := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [pairs,List.map_cons,total_cons,← pairs,ih];rfl
  rw [target,he];rfl

theorem Valid.data (h : Valid L) :
    Positive (pairs L) ∧ Below (pairs L) ∧ Grove.Diagonal.Sorted (pairs L) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ho,hn,hl⟩ := h.2.1 x hx
    have ht := bits_tree ho hl
    refine ⟨ht,?_⟩
    change bits x ≠ []
    intro he
    rw [he] at ht
    exact hn ht.eval.symm
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (h.2.1 x hx).2.2.trans_lt (by decide : Arch.ceiling < ceiling)
  rw [Grove.Diagonal.Sorted,pairs,List.pairwise_map];exact h.2.2

theorem Valid.result (h : Valid L) :
    standard (output L) ∧ Val (output L) (input L) ∧ isOT (input L) = true := by
  obtain ⟨hp,hl,hd⟩ := h.data
  rw [← target_pairs]
  exact ⟨(assembled hp hl hd (by simpa [pairs] using h.1)).1,
    (assembled hp hl hd (by simpa [pairs] using h.1)).2,(good hp hl hd).root⟩

def split? : T → Option (List T)
  | z => some []
  | psi i (psi j z x) t =>
      if i = wT ∧ j = wT then (split? t).map (x :: ·) else none
  | _ => none

theorem split_body (L : List T) : split? (body L) = some L := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [body,split?,ih]

theorem body_split (h : split? x = some L) : body L = x := by
  induction x generalizing L with
  | z => simp [split?] at h;rw [h];rfl
  | psi i a t _ _ ih =>
    cases a with
    | z => contradiction
    | psi j b y =>
      cases b with
      | psi => contradiction
      | z =>
        rw [split?] at h
        split at h
        · rename_i he
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨K,hk,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [body,ih hk]
        contradiction

def parse? : T → Option (List T)
  | psi z t z => split? t
  | _ => none

theorem parse_iff : parse? x = some L ↔ x = input L := by
  refine ⟨fun h => ?_,by rintro rfl;exact split_body _⟩
  match x with
  | psi z t z => exact congrArg (fun b => psi z b z) (body_split h).symm
  | z | psi (.psi ..) _ _ | psi z _ (.psi ..) => contradiction

def accept (L : List T) := decide (L ≠ []) &&
  L.all (fun y => isOT y && (decide (y ≠ z) && decide (y ≤ Arch.ceiling))) &&
  decide (L.Pairwise (fun a b => b ≤ a))

theorem accept_iff : accept L = true ↔ Valid L := by simp [accept,Valid,and_assoc]

def convert? (x : T) : Option Mat :=
  (parse? x).bind fun L => if accept L then some (output L) else none

theorem convert_iff : convert? x = some M ↔ ∃ L, Valid L ∧ x = input L ∧ M = output L := by
  rw [convert?,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨L,hl,he⟩
    split at he
    · exact ⟨L,accept_iff.mp (by assumption),parse_iff.mp hl,(Option.some.inj he).symm⟩
    contradiction
  rintro ⟨L,h,rfl,rfl⟩
  exact ⟨L,parse_iff.mpr rfl,if_pos (accept_iff.mpr h)⟩

theorem sound (h : convert? x = some M) : standard M ∧ Val M x ∧ isOT x = true := by
  obtain ⟨L,hL,rfl,rfl⟩ := convert_iff.mp h
  exact hL.result

#print axioms convert_iff
#print axioms sound
end Ytosk.Inverse.Canopy

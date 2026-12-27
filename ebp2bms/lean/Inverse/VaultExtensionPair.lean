import Inverse.VaultExtension

/-! # Only the last two adjacent pairs can violate the order of counted children -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Data
variable (h : Data M p)
include h

omit h in
theorem neighbors (f : Nat → T) (A : List Nat)
    (ht : ∀ B a b C, A = B ++ a::b::C → f b ≤ f a) :
    (A.map f).Pairwise (fun a b => b ≤ a) := by
  rw [List.pairwise_map]
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha := ih (fun B b c C he => ht (a::B) b c C (by rw [he];rfl))
    apply List.pairwise_cons.mpr
    refine ⟨?_,ha⟩
    cases A with
    | nil => simp
    | cons b B =>
      have hh := ht [] a b B rfl
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact hh
      exact le_trans ((List.pairwise_cons.mp ha).1 c hc) hh

theorem old {a b : Nat} (ha : a ∈ CL M i) (hb : b ∈ CL M i) (hab : a < b) :
    a ∈ CL (M.take p) i := by
  have hl := h.len
  have hia := (mem_children (cl_mem_children ha)).1
  have hbl := (mem_children (cl_mem_children hb)).2
  have hap : a < p := by omega
  have hpa : p ∉ children M a := by
    intro he
    have hp := (mem_children_iff.mp he).2
    have hh := anc_between (anc0_of_par M 0 a p hp) b hab.le (by omega)
    have := (anc0_par hh hab.ne (mem_children_iff.mp (cl_mem_children hb)).2).le
    omega
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (cnt_take_of_M hl (by omega) hap hpa
    (of_decide_eq_true (List.mem_filter.mp ha).2))⟩
  rw [children_take];exact List.mem_filter.mpr ⟨cl_mem_children ha,decide_eq_true hap⟩

theorem unchanged {a b : Nat} (ha : a ∈ CL (M.take p) i) (hb : b ∈ CL (M.take p) i)
    (hab : a < b) : ¬ ChgX M p true a := by
  have I := h.inv
  exact fun hd => chg_last h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab
    (cl_mem_children ha) hd _ (cl_mem_children hb) hab (of_decide_eq_true (List.mem_filter.mp hb).2)

omit h in
theorem descending {a b : Nat} {A : List Nat}
    (hs : A.Pairwise (· < ·)) (hd : (A.map ρ.o).Pairwise (fun a b => b ≤ a))
    (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) : ρ.o b ≤ ρ.o a := by
  rw [List.pairwise_map] at hd
  induction A with
  | nil => contradiction
  | cons c A ih =>
    obtain ⟨hc,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hd',hd⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hb with rfl|hb₁
    · rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      exact (hab.not_ge (hc _ ha).le).elim
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hd' _ hb₁
    exact ih hs hd ha hb₁

theorem increased {a : Nat} (ha : a ∈ CL M i) (hj : j ∈ CL M i) (haj : a < j)
    (hh : (valuation M).o a < (valuation M).o j)
    (h' : j ∈ CL (M.take p) i) : (valuation (M.take p)).o j < (valuation M).o j := by
  have ha' := h.old ha hj haj
  have hp := Sibling.take (i:=p) h.std
  have hi := (mem_children (cl_mem_children ha')).2
  have hid := (mem_children (cl_mem_children ha')).1
  have hd := h.pre.dec i (hid.trans hi)
  rw [cvals_eq_mapC (consistent hp.1 hp.2)] at hd
  rw [(h.agree (by rwa [lenT h.len] at hi : a < p)).1 (h.unchanged ha' h' haj)] at hh
  exact (descending (cl_sorted _ _) hd ha' h' haj).trans_lt hh

#print axioms increased
end Data
end Ytosk.Inverse.Extension

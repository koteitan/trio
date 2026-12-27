import Inverse.VaultSeedLists

/-! # A larger list of counted siblings has a larger accumulated argument -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne


open Extension Extension.Walk
omit h hp hne in
theorem grow_before {A : List Nat} (H : Extension.Data P p)
    (hg : Good3 P (valuation P)) (hi : i < p) (he : CL P i = A ++ [q])
    (hpre : ∃ R, A = CL (P.take p) i ++ R)
    (hc : CL (P.take p) i ≠ []) :
    (valuation P).v i = (valuation (P.take p)).v i ∧
    input (P.take p) i ≤ t2B ((valuation P).v i) (valuation P) A := by
  have hl := H.len
  have ht := Sibling.take (i:=p) H.std
  have hcp := consistent H.std.1 H.std.2
  have hct := consistent ht.1 ht.2
  have hi' : i < (P.take p).length := by rwa [lenT hl]
  obtain ⟨K,j,hj⟩ := (AT0.nil_or_snoc _).resolve_left hc
  obtain ⟨R,rfl⟩ := hpre
  have hm : j ∈ CL (P.take p) i := by simp [hj]
  have hm' : j ∈ CL P i := by simp [he,hj]
  have hjl := (mem_children (cl_mem_children hm)).2
  have hjp : j < p := by rwa [lenT hl] at hjl
  have hjm := (mem_children (cl_mem_children hm')).2
  have he' : CL P i = K ++ j::(R ++ [q]) := by simp [he,hj]
  have hv := (same H he' hm).1
  obtain ⟨_,s,y,hy⟩ := single_o hct H.pre hjl
  obtain ⟨hot,t,w,hw⟩ := single_o hcp hg hjm
  have hh := (Truncation.erase H.std H.len hg H.pre.ot_o).2 j hjp
  have hu := move H he' hm hot hh.1 hy hw
  have hs (d) (hd : d ∈ CL (P.take p) i) := single_o hct H.pre (mem_children (cl_mem_children hd)).2
  have hd := (cl_vals hct H.pre hi').2
  have ho (d) (hd : d ∈ CL P i) := single_o hcp hg (mem_children (cl_mem_children hd)).2
  have hd' := (cl_vals hcp hg (by omega : i < P.length)).2
  refine ⟨hv.symm,?_⟩
  rw [hj] at hs hd
  rw [he,hj] at ho hd'
  rw [List.map_append,List.map_append] at hd'
  have hp := (List.pairwise_append.mp hd').1
  have hl' := (List.pairwise_append.mp hp).1
  rw [input,hj,(append_step hs hd hy).1]
  apply hu.trans
  have h₁ (d) (hm : d ∈ K ++ [j]) := ho d (List.mem_append_left _ (List.mem_append_left _ hm))
  rw [← (append_step h₁ hl' hw).1]
  have hsi : ∀ t ∈ (K ++ [j]).map (valuation P).o ++ R.map (valuation P).o, Single t := by
    rw [← List.map_append]
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ho _ (List.mem_append_left _ he)
  unfold t2B
  conv_rhs => rw [List.map_append,sumN_append_dec hsi hp,spArg_app]
  exact le_spArg _ _ _ (isOT_sumN _ (fun t ht => (hsi t (List.mem_append_right _ ht)).1))

#print axioms grow_before

end Indirect
end Ytosk.Inverse.ThirdRow


import Inverse.VaultTruncateApply

/-! # Deleting a counted last column bounds the argument before its contribution -/
namespace Ytosk.Inverse.Truncation
open T Forest AT0
open Principal (standard)
variable {M : Mat} {i j p : Nat} {ρ τ : Valn} {rk : Bool → Nat → Nat}


variable (h : Data M p ρ τ rk)
include h

theorem before_last (hi : i < p) {K : List Nat} (hk : CL M i = K ++ [p]) :
    spArg (τ.v i) z (sumN ((CL (M.take p) i).map τ.o)) ≤
      spArg (ρ.v i) z (sumN (K.map ρ.o)) := by
  have I := inv h
  have ht : i < (M.take p).length := by rwa [size h]
  have hm : i < M.length := by have := h.len;omega
  rcases AT0.nil_or_snoc (CL (M.take p) i) with hnil|⟨L,c,hc⟩
  · rw [hnil];exact z_le _
  obtain ⟨R,hr⟩ := cl_prefix h.len I.r0p I.z2 I.sibDec I.z1c I.uat hi
  have hmem : c ∈ CL (M.take p) i := by simp [hc]
  have hj := cl_mem_children hmem
  have hb : Counted (M.take p) i c := of_decide_eq_true (List.mem_filter.mp hmem).2
  have hct := (mem_children hj).2
  have hcp : c < p := by rwa [size h] at hct
  have hcm : c < M.length := by have := h.len;omega
  have hl := (monotone h hcp).1
  have he := v_same_of_cnt h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.full h.good h.pre h.ord hi hj hb
  have hs : L.map τ.o = L.map ρ.o := by
    apply List.map_congr_left
    intro d hd
    have hdt : d ∈ CL (M.take p) i := by simp [hc,hd]
    have hdc := cl_sorted (M.take p) i
    rw [hc] at hdc
    exact o_same_before_cnt h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.full h.good h.pre h.ord
      (cl_mem_children hdt) hj ((List.pairwise_append.mp hdc).2.2 d hd c (by simp)) hb
  have hr' : R ≠ [] := by
    intro hz
    rw [hz,List.append_nil] at hr
    have hx : p ∈ CL (M.take p) i := by rw [← hr,hk];simp
    have := (mem_children (cl_mem_children hx)).2
    rw [size h] at this
    omega
  obtain ⟨R',d,hd⟩ := (AT0.nil_or_snoc R).resolve_left hr'
  have hK := hk.symm.trans hr
  rw [hd,← List.append_assoc] at hK
  have heq := congrArg List.length hK
  simp only [List.length_append,List.length_singleton] at heq
  have hK := List.append_inj hK (by rw [List.length_append];omega)
  · obtain ⟨hsM,hpM⟩ := cl_vals h.full h.good hm
    rw [hk,List.map_append] at hsM hpM
    have hsK : ∀ t ∈ K.map ρ.o, Single t := fun t ht => hsM t (List.mem_append_left _ ht)
    have hpK := (List.pairwise_append.mp hpM).1
    rw [hK.1,hc,List.map_append,List.map_append,List.map_singleton] at hsK hpK
    have hp := (List.pairwise_append.mp hpK).1
    obtain ⟨s,y,ht'⟩ := o_psi_form h.pre hct
    obtain ⟨v,w,hm'⟩ := o_psi_form h.full hcm
    have hh := bare h hcp ht' hm'
    have hy := h.ot c hcp
    have hw := h.good.ot_o c hcm
    have hc' := o_last_form h.pre ht (sub_ot h hi) hc
      (fun _ hx => single_oT h.pre (regular h) (mem_children (cl_mem_children hx)).2)
      (node h hi (monotone h hi).2 (fun _ hj _ => (monotone h hj).1)).2 ht'
    rw [o_cl_eq h.pre (good h) ht] at hc'
    have hts := single_o h.full h.good hcm
    rw [ht'] at hy hl
    rw [hm'] at hw hl
    rw [(psi.inj hc').2.1,he,hs,hK.1,hc,List.map_append,List.map_append,List.map_singleton,
      sumN_append_dec hsK hpK,spArg_app,sumN_append_dec
        (fun t ht => hsK t (List.mem_append_left _ ht)) hp,sumN_singleton hts,spArg_app,hm',spArg_single]
    refine (step_mono_mix hy hw hl hh).trans (le_spArg _ _ _ ?_)
    exact isOT_sumN _ fun t ht => (hsK t (List.mem_append_right _ ht)).1

#print axioms before_last
end Ytosk.Inverse.Truncation

import Inverse.VaultTruncateSub

/-! # Simultaneous monotonicity of every output and subscript on a one-column deletion -/
namespace Ytosk.Inverse.Truncation
open T Forest AT0
open Principal (standard)
variable {M : Mat} {i j p : Nat} {ρ τ : Valn} {rk : Bool → Nat → Nat}

variable (h : Data M p ρ τ rk)
include h


theorem regular : GoodOT (M.take p) τ :=
  ⟨fun _ hi => h.ot _ (by rwa [size h] at hi),fun _ hi => sub_ot h (by rwa [size h] at hi)⟩

theorem bare {s y v w : T} (hi : i < p)
    (ht : τ.o i = psi s y z) (hm : ρ.o i = psi v w z) : y = z ∨ s = v := by
  have I := inv h
  have ht' : i < (M.take p).length := by rwa [size h]
  have hm' : i < M.length := by have := h.len;omega
  by_cases hc : ChgX M p false i
  · have hh := ((chg_struct h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hi).2.1
    rw [(h.pre _ ht').1,WfQrL10.oRhs_sub (fun c he => not_counted_iff (hh c he)),
      sf,sf,sp,add_z_right] at ht
    exact .inl (psi.inj ht).2.1.symm
  have he := (chg_off h.len h.full h.good h.pre h.ord i hi).2 hc
  obtain ⟨a,ha⟩ := o_psi_sub h.pre ht'
  obtain ⟨b,hb⟩ := o_psi_sub h.full hm'
  rw [he] at ha
  exact .inr ((psi.inj (ht.symm.trans ha)).1.trans (psi.inj (hb.symm.trans hm)).1)

theorem node (hi : i < p) (hv : τ.v i ≤ ρ.v i)
    (ho : ∀ j, j < p → rk true j < rk true i → τ.o j ≤ ρ.o j) :
    τ.o i ≤ ρ.o i ∧ ((CL (M.take p) i).map τ.o).Pairwise (fun a b => b ≤ a) := by
  have I := inv h
  have ht : i < (M.take p).length := by rwa [size h]
  have hm : i < M.length := by have := h.len;omega
  rcases AT0.nil_or_snoc (CL (M.take p) i) with hnil|⟨L,c,hc⟩
  · have hd : ((CL (M.take p) i).map τ.o).Pairwise (fun a b => b ≤ a) := by simp [hnil]
    refine ⟨?_,hd⟩
    rw [o_cl_eqT h.pre (regular h) ht hd,hnil,List.map_nil,o_cl_eq h.full h.good hm]
    exact (le_psi_sub hv).trans (psi_arg_le (z_le _))
  obtain ⟨R,hr⟩ := cl_prefix h.len I.r0p I.z2 I.sibDec I.z1c I.uat hi
  have hmem : c ∈ CL (M.take p) i := by simp [hc]
  have hj := cl_mem_children hmem
  have hb : Counted (M.take p) i c := of_decide_eq_true (List.mem_filter.mp hmem).2
  have hct := (mem_children hj).2
  have hcp : c < p := by rwa [size h] at hct
  have hcm : c < M.length := by have := h.len;omega
  have hl := ho c hcp ((h.ord _ ht).2.1 c hj hb.1 hb.2)
  have he := v_same_of_cnt h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.full h.good h.pre h.ord hi hj hb
  have hs : L.map τ.o = L.map ρ.o := by
    apply List.map_congr_left
    intro d hd
    have hdt : d ∈ CL (M.take p) i := by simp [hc,hd]
    have hdc := cl_sorted (M.take p) i
    rw [hc] at hdc
    exact o_same_before_cnt h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.full h.good h.pre h.ord
      (cl_mem_children hdt) hj ((List.pairwise_append.mp hdc).2.2 d hd c (by simp)) hb
  obtain ⟨hsM,hpM⟩ := cl_vals h.full h.good hm
  rw [hr,hc,List.map_append,List.map_append,List.map_singleton] at hsM hpM
  have hp := (List.pairwise_append.mp hpM).1
  have hp' := List.pairwise_append.mp hp
  have hd : ((CL (M.take p) i).map τ.o).Pairwise (fun a b => b ≤ a) := by
    rw [hc,List.map_append,List.map_singleton,hs]
    refine List.pairwise_append.mpr ⟨hp'.1,by simp,?_⟩
    intro t ht b hb
    obtain rfl := List.mem_singleton.mp hb
    exact hl.trans (hp'.2.2 _ ht _ (by simp))
  refine ⟨?_,hd⟩
  obtain ⟨s,y,ht'⟩ := o_psi_form h.pre hct
  obtain ⟨v,w,hm'⟩ := o_psi_form h.full hcm
  have hh := bare h hcp ht' hm'
  have hy := h.ot c hcp
  have hw := h.good.ot_o c hcm
  have hc' := o_last_form h.pre ht (sub_ot h hi) hc
    (fun _ hx => single_oT h.pre (regular h) (mem_children (cl_mem_children hx)).2) hd ht'
  have hts := single_o h.full h.good hcm
  rw [ht'] at hy hl
  rw [hm'] at hw hl
  rw [hc',he,hs,o_cl_eq h.full h.good hm,hr,hc,List.map_append,List.map_append,List.map_singleton,
    sumN_append_dec hsM hpM,spArg_app,sumN_append_dec
      (fun t ht => hsM t (List.mem_append_left _ ht)) hp,sumN_singleton hts,spArg_app,hm',spArg_single]
  refine psi_arg_le ((step_mono_mix hy hw hl hh).trans (le_spArg _ _ _ ?_))
  exact isOT_sumN _ fun t ht => (hsM t (List.mem_append_right _ ht)).1

theorem monotone (hi : i < p) : τ.o i ≤ ρ.o i ∧ τ.v i ≤ ρ.v i := by
  suffices ∀ n i, i < p → (rk true i < n → τ.o i ≤ ρ.o i) ∧ (rk false i < n → τ.v i ≤ ρ.v i) by
    exact ⟨(this _ i hi).1 (Nat.lt_succ_self _),(this _ i hi).2 (Nat.lt_succ_self _)⟩
  intro n
  induction n with
  | zero => intro i hi;constructor <;> intro <;> omega
  | succ n ih =>
    intro i hi
    have hv := (h.ord i (by rwa [size h])).1
    constructor
    · intro hr
      exact (node h hi ((ih _ hi).2 (by omega))
        (fun _ hj hl => (ih _ hj).1 (by omega))).1
    intro hr
    exact sub_le h hi (fun _ hj hl => (ih _ hj).1 (by omega)) (fun _ hj hl => (ih _ hj).2 (by omega))

theorem good : Good3 (M.take p) τ := by
  refine ⟨(regular h).ot_o,(regular h).ot_v,fun i hi => ?_⟩
  rw [cvals_eq_map' i (fun _ hc => single_ne_z (single_oT h.pre (regular h) (mem_children hc).2))]
  rw [size h] at hi
  exact (node h hi (monotone h hi).2 (fun _ hj _ => (monotone h hj).1)).2

#print axioms monotone
#print axioms good
end Ytosk.Inverse.Truncation

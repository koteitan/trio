import Inverse.VaultWalkGrowth

/-! # When the subscript changes, only the new leaf can affect the argument -/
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

theorem only_last (H : Data M p) (hj : j < p) (ht : topped (M.take p) j = true) :
    CL M j = [] ∨ CL M j = [p] := by
  have hs := Sibling.take (i:=p) H.std
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  have hl := H.len
  have hall (c) (hc : c ∈ CL M j) : c = p := by
    have hcm := (mem_children (cl_mem_children hc)).2
    by_contra hn
    have hcp : c < p := by omega
    have he : c ∈ children (M.take p) j := by
      rw [children_take]; exact List.mem_filter.mpr ⟨cl_mem_children hc,decide_eq_true hcp⟩
    unfold topped at ht
    cases hh : (children (M.take p) j).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp hh] at he;contradiction
    | some b =>
      rw [hh] at ht
      have hb : col (M.take p) b = bump (M.take p) j := of_decide_eq_true ht
      have h₂ := I.bumpE2 _ _ (List.mem_of_getLast? hh) hb
      obtain ⟨K,hK⟩ := List.getLast?_eq_some_iff.mp hh
      have hcb := all_bump_of_last I.r0p I.z2 I.sibDec I.z1c h₂ hK hb _ he
      rw [col_take M hcp,bump_take M hj] at hcb
      have hn : Counted M j c := of_decide_eq_true (List.mem_filter.mp hc).2
      exact hn.1 hcb
  have hsort := cl_sorted M j
  cases he : CL M j with
  | nil => exact .inl rfl
  | cons c C =>
    rw [he] at hall hsort
    have hcp := hall c (by simp)
    have hC : C = [] := List.eq_nil_iff_forall_not_mem.mpr fun d hd =>
      (List.pairwise_cons.mp hsort).1 d hd |>.ne (hcp.trans (hall d (by simp [hd])).symm)
    simp [hcp,hC]

theorem small (hx : x ∈ comps a (if n = 0 then one else omega one)) : x ≤ one := by
  by_cases hh : lt z a = true
  · split at hx
    · simp [one,comps,hh] at hx
    change x ∈ comps a (psi z one z) at hx
    simp [comps,hh] at hx
  split at hx
  · simp [one,comps,hh] at hx
    subst x;exact z_le _
  change x ∈ comps a (psi z one z) at hx
  simp [comps,one,hh] at hx
  rcases hx with rfl|rfl
  · exact le_rfl
  exact z_le _

theorem last_parent (h : Ready M ρ rk i) (hj : j ∈ CL M i) (hp : p ∈ children M j) :
    vOpt ρ (par M 1 p) = ρ.v j ∨ vOpt ρ (par M 1 p) ≤ ρ.v i := by
  cases he : par M 1 p with
  | none => exact .inr (z_le _)
  | some m =>
    have hpi := (mem_children_iff.mp hp).2
    have hji := (mem_children_iff.mp (cl_mem_children hj)).2
    rw [par1_find,ancL_eq hpi,List.find?_cons] at he
    by_cases ht : entry M 1 j < entry M 1 p
    · simp only [decide_eq_true ht] at he;cases he;exact .inl rfl
    simp only [decide_eq_false ht] at he
    rw [ancL_eq hji,List.find?_cons] at he
    by_cases hm : entry M 1 i < entry M 1 p
    · simp only [decide_eq_true hm] at he;cases he;exact .inr le_rfl
    simp only [decide_eq_false hm] at he
    exact .inr (h.find i h.size (h.rank i h.size).1 _ m (by omega) he).le

theorem top_arg (H : Data M p) (h : Ready M ρ rk i) (hj : j ∈ CL M i)
    (hjp : j < p) (ht : topped (M.take p) j = true)
    (he : ρ.o j = psi s y z) (hx : x ∈ comps (ρ.v i) y) : x ≤ one ∨ x ∈ comps (ρ.v i) (ρ.v j) := by
  have hcl := only_last H hjp ht
  have hl := (mem_children (cl_mem_children hj)).2
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hr := (h.rank _ h.size).2.1 j (cl_mem_children hj) hc.1 hc.2
  have h' : Ready M ρ rk j := ⟨h.cons,h.rank,hl,
    fun d hd hk => h.sub d hd (hk.trans hr),fun d hd hk => h.out d hd (hk.trans hr)⟩
  have ho := o_cl_loc h.cons hl (h.child hj).2.1
    (fun d hd => ⟨(h'.child hd).2.2,o_psi_form h.cons (mem_children (cl_mem_children hd)).2⟩)
    (by rcases hcl with hh|hh <;> simp [hh])
  rw [(psi.inj (he.symm.trans ho)).2.1] at hx
  rcases hcl with hh|hh
  · rw [hh] at hx;exact False.elim (List.not_mem_nil hx)
  have hm : p ∈ CL M j := by simp [hh]
  obtain ⟨hop,hvp⟩ := h'.leaf hm H.len
  rw [hh,List.map_singleton,sumN_singleton ⟨(h'.child hm).2.2,_,_,hop⟩,
    hop,spArg_single,step,if_neg (fun h => T.not_lt_z _ h.1),add_z_left] at hx
  by_cases hh : lt (ρ.v p) (ρ.v i) = true
  · simp [comps,hh] at hx
  simp [comps,hh] at hx
  rcases hx with rfl|hx
  · exact .inl (z_le _)
  rw [hvp] at hx
  split at hx
  · contradiction
  rcases comps_add _ _ _ _ hx with hx|hx
  · rcases last_parent h hj (cl_mem_children hm) with hh|hh
    · rw [hh] at hx;exact .inr hx
    rw [comps_nil_of_le (h'.parent_ot hm) hh] at hx;contradiction
  exact .inl (small hx)

#print axioms top_arg
end Walk
end Ytosk.Inverse.Extension

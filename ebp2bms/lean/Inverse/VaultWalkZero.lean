import Inverse.VaultWalkFresh

/-! # Only zero can occur as a visible component of the new argument -/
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

theorem zero (hv : isOT v = true) (hle : v ≤ a)
    (he : t = z ∨ t = add v one) (hx : x ∈ comps a (psi t z z)) : x = z := by
  by_cases ht : lt t a = true
  · simp [comps,ht] at hx
  simp [comps,ht] at hx
  rcases hx with hx|hx
  · exact hx
  rcases he with rfl|rfl
  · contradiction
  rcases comps_add _ _ _ _ hx with hh|hh
  · rw [comps_nil_of_le hv hle] at hh;contradiction
  by_cases hz : lt z a = true <;> simp [one,comps,hz] at hh
  exact hh

theorem fresh_arg (H : Data M p) (h : Ready M ρ rk i) (hj : j ∈ CL M i)
    (hn : j ∉ CL (M.take p) i) (hp : p ∈ children M j)
    (he : ρ.o j = psi s y z) (hx : x ∈ comps (ρ.v i) y) : x = z := by
  obtain ⟨hu,hcl⟩ := fresh H hj hn hp
  have I := H.inv
  have h₂ := (root I (cl_mem_children hj) hu).2.1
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
  have hpm : entry M 2 p = 0 := by
    by_contra hn'
    have hf := (mem_children_iff.mp hp).2
    have ht := (sInvXJ_std H.std.1 H.std.2).2 p j hn' hf
    have hb : Counted M j p := of_decide_eq_true (List.mem_filter.mp hm).2
    apply hb.1
    rw [col_eq_entries,bump,I.r0p _ _ hf,le_antisymm (I.z1c _ _ h₂ hp) ht,
      show entry M 2 p = 1 by have := I.z2 p;omega]
  obtain ⟨hop,hvp⟩ := h'.leaf hm H.len
  rw [hh,List.map_singleton,sumN_singleton ⟨(h'.child hm).2.2,_,_,hop⟩,
    hop,spArg_single,step,if_neg (fun h => T.not_lt_z _ h.1),add_z_left] at hx
  apply zero (h'.parent_ot hm) (below h I hj hp h₂) _ hx
  rw [hvp,if_pos hpm]
  split <;> simp

#print axioms fresh_arg
end Walk
end Ytosk.Inverse.Extension

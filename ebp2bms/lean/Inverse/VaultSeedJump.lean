import Inverse.VaultSeedFlat

/-! # A terminal grandchild upgrades across its parent -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

theorem Flat.mem (h : Flat M r q d e) : e ∈ CL M d := by
  obtain ⟨A,ha⟩ := h.tail; simp [ha]

theorem Flat.jump (hf : Flat M r q d e) (hs : standard M) (hg : Good3 M (valuation M))
    (hq : q ∈ children M r) (hu : upg M (q-1) = some q) (he : CL M e = []) :
    upg M e = some (e+1) ∧ e+1 ∈ children M r ∧ (e+1 = q ∨ Chain M r q (e+1)) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨hi,h₂,h₁⟩ := Extension.Walk.root X.toSInv hq hu
  have hd := cl_mem_children hf.toFront.mem
  have hem := cl_mem_children hf.mem
  have hm := (mem_children hq).1.trans (mem_children hq).2
  have H : Ready M (valuation M) rk r :=
    ⟨consistent hs.1 hs.2,hr,hm,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩
  have hguard : Guard M r q := ⟨anc0_of_child hq,le1_par1_up ⟨hm,hm,.refl⟩ h₁ (mem_children hq).2⟩
  rcases (skip he hf.walk).cases_head with h|⟨f,hs',hp⟩
  · cases h;exact (hf.next.ne rfl).elim
  have := hf.zero
  cases hs' with
  | bump => omega
  | @upgrade _ j hme _ _ hU =>
    obtain ⟨m,hp',hj,heq,hcase⟩ := upg_facts hU
    rw [hf.parent] at hp';cases hp'
    have hjm := mem_children_iff.mpr ⟨upg_lt hme hU,hj⟩
    have hj₂ : entry M 2 j = 1 := by
      obtain ⟨_,_,_,hc,_⟩ := upg_spec hU
      have := e2_of_col hc;have := X.z2 j;omega
    have h₃ := par1_entry_lt hf.parent
    have hj₁ := T0H10Core.par1_row_eq_succ X.r1s hf.parent
    have hc := follow H X hi hguard h₂ hjm (heq.trans hj₁) hj₂ (ranked X hr hjm (by omega)) hp
    rcases hcase with hcase|⟨ha,hlt⟩
    · subst j; exact ⟨hU,hjm,hc⟩
    have hld := anc0_par ha hlt.ne (mem_children_iff.mp hem).2
    have hje : j = d := by
      by_contra h
      exact (mem_children hjm).1.not_ge (anc0_par hld h (mem_children_iff.mp hd).2).le
    subst j
    obtain ⟨j,hj'⟩ := (hc.resolve_left hf.before.ne).first
    have hh := empty X.toSInv (mem_children hd).2 (hj'.forward X).2.1
    exact (List.ne_nil_of_mem hf.mem hh).elim

#print axioms Flat.jump

end Indirect
end Ytosk.Inverse.ThirdRow


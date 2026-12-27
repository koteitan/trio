import Inverse.VaultWalkPath

/-! # The row-one ancestor remains visible along an upgrade path -/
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

def Guard (M : Mat) (i j : Nat) := Anc0 M i j ∧ TRIO.le1 M i j

theorem Guard.parent (hg : Guard M i d) (hne : d ≠ i) (hc : d ∈ children M j) :
    Guard M i j := by
  have hp := (mem_children_iff.mp hc).2
  have ha := anc0_par hg.1 hne.symm hp
  exact ⟨ha,guard_par ha hp (mem_children hc).2 hg.2⟩

theorem row_one (hg : TRIO.le1 M i j) : Anc0 M i j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases he : j = i
    · rw [he];exact .refl _
    obtain ⟨m,hm,hh⟩ := le1_par1_down hg he
    exact (ih m (par_lt _ _ _ _ hm) hh).trans (anc0_of_par M 1 m j hm)

theorem guard (I : SInv M) (hi : entry M 2 i = 0) (hf : ColStep M f f')
    (hl : rk f'.1 f'.2 < rk true i) (hg : Guard M i f'.2) : Guard M i f.2 := by
  cases hf with
  | @counted d e L hd hCL =>
    have he : e ∈ CL M d := by simp [hCL]
    exact hg.parent (by intro he;change e = i at he;subst e;exact Nat.lt_irrefl _ hl) (cl_mem_children he)
  | uncounted => exact hg
  | @upgrade d e hd h₁ h₂ hu =>
    obtain ⟨m,hm,hp,hcol,_⟩ := upg_spec hu
    have he : e ≠ i := by intro he;subst e;have := e2_of_col hcol;omega
    obtain ⟨m',hm',hh⟩ := le1_par1_down hg.2 he
    rw [hp] at hm';cases hm'
    obtain ⟨k,hk,h₀⟩ := upg_target_par0 I.r0p hu
    rw [hm] at hk;cases hk
    exact ⟨(anc0_par hg.1 he.symm h₀).trans (anc0_of_par M 1 _ _ hm),le1_par1_up hh hm hd⟩
  | @bump d j k J R K hd h₁ h₂ hch hb _ hk =>
    have hk' := hg.parent (by intro he;change k = i at he;subst k;exact Nat.lt_irrefl _ hl)
      (show k ∈ children M j by simp [hk])
    exact hk'.parent (by intro he;subst j;have := e2_of_col hb;omega)
      (show j ∈ children M d by simp [hch])

variable (h : Ready M ρ rk i)
include h

theorem visible (hg : Guard M i j) (hj : rk false j < rk true i) :
    ρ.v i ≤ ρ.v j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases he : j = i
    · subst j;exact le_rfl
    obtain ⟨m,hm,hg'⟩ := le1_par1_down hg.2 he
    have hjm := hg.2.2.1
    have h1 : entry M 1 j ≠ 0 := by have := par1_entry_lt hm;omega
    have ha := row_one hg'
    exact (ih m (par_lt _ _ _ _ hm) ⟨ha,hg'⟩
      ((((h.rank j hjm).2.2 h1).1 m hm).trans hj)).trans (h.higher _ _ _ le_rfl hj hjm h1 hm).le
end Walk
end Ytosk.Inverse.Extension

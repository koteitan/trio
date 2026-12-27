import Inverse.VaultWalkCarry

/-! # The earlier accumulator already contains every visible component of the upgrade -/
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

theorem root (I : SInv M) (hj : j ∈ children M i) (hu : upg M (j-1) = some j) :
    entry M 2 i = 0 ∧ entry M 2 j = 1 ∧ par M 1 j = some i := by
  obtain ⟨m,he,hp⟩ := upg_target_par0 I.r0p hu
  rw [(mem_children_iff.mp hj).2] at hp;cases hp
  obtain ⟨k,hk,h₁,hcol,_⟩ := upg_spec hu
  rw [he] at hk;cases hk
  have := I.z2 j
  have := e2_of_col hcol
  exact ⟨by omega,by omega,h₁⟩

theorem path (X : SInvX M) {A C : List Nat} (he : CL M i = A ++ j::C)
    (hu : upg M (j-1) = some j) :
    ∃ L d, A = L ++ [d] ∧ ColPath M (true,d) (false,j) := by
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨d,hd,hdj,hmax,hpath⟩ := previous X (cl_mem_children hj) hu
  have hm : d ∈ A := by rw [← before he];simp [hd,hdj]
  have hs := cl_sorted M i
  rw [he] at hs
  obtain ⟨L,hL⟩ := c1_last_list (List.pairwise_append.mp hs).1 hm
    (fun e hh => hmax e (by simp [he,hh]) ((sib_order (cl_sorted _ _) he).1 _ hh))
  exact ⟨L,d,hL,hpath⟩

theorem stored (h : Ready M ρ rk i) (X : SInvX M) (hh : Earlier M ρ rk i)
    {A C : List Nat} (he : CL M i = A ++ j::C) (hu : upg M (j-1) = some j)
    (hd : (A.map ρ.o).Pairwise (fun a b => b ≤ a))
    (hx : x ∈ comps (ρ.v i) (ρ.v j)) :
    x ∈ comps (ρ.v i) (t2B (ρ.v i) ρ A) := by
  obtain ⟨L,d,rfl,hp⟩ := path X he hu
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨h₂,_,h₁⟩ := root X.toSInv (cl_mem_children hj) hu
  have hg : Guard M i j := ⟨anc0_of_par M 1 _ _ h₁,
    le1_par1_up ⟨h.size,h.size,.refl⟩ h₁ (mem_children (cl_mem_children hj)).2⟩
  have hm : d ∈ CL M i := by simp [he]
  have hc : Counted M i d := of_decide_eq_true (List.mem_filter.mp hm).2
  have hl := (h.rank _ h.size).2.1 d (cl_mem_children hm) hc.1 hc.2
  obtain ⟨hg',hc'⟩ := carry (x:=x) h X.toSInv h₂ hh hp hl hg hx
  have hs (e) (he' : e ∈ L ++ [d]) : Single (ρ.o e) := by
    have hh' : e ∈ CL M i := by rw [he];exact List.mem_append_left _ he'
    exact ⟨(h.child hh').2.2,o_psi_form h.cons (mem_children (cl_mem_children hh')).2⟩
  obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hm)).2
  rw [sf_ot (h.child hm).2.1] at hy
  rw [(append_step hs hd hy).1]
  exact pass_step hc' (visible h hg' (h.child hm).1) hy (h.child hm).2.2

#print axioms stored
end Walk
end Ytosk.Inverse.Extension

import Inverse.VaultWalkBump

/-! # Transport from a subscript to an earlier counted child's argument -/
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

def Carries (ρ : Valn) (u x : T) : ColCall → Prop
  | (false,d) => x ∈ comps u (ρ.v d)
  | (true,d) => ∃ y, ρ.o d = psi (ρ.v d) y z ∧
      (x ∈ comps u y ∨ (y = z ∧ x ∈ comps u (ρ.v d)))

theorem carries_out (hc : Carries ρ u x (true,d)) (hv : u ≤ ρ.v d) :
    x ∈ comps u (ρ.o d) := by
  obtain ⟨y,he,hy|hy⟩ := hc
  · rw [he];exact comps_psi_mem_of hv.not_gt (.inr (.inl hy))
  rw [he];exact comps_psi_mem_of hv.not_gt (.inr (.inr (.inl hy.2)))

theorem pass_step {B : T} (hc : Carries ρ u x (true,d)) (hv : u ≤ ρ.v d)
    (hy : ρ.o d = psi (ρ.v d) y z) (ho : isOT (ρ.o d) = true) :
    x ∈ comps u (step a B (ρ.v d) y z) := by
  obtain ⟨t,ht,hh⟩ := hc
  obtain rfl := (psi.inj (ht.symm.trans hy)).2.1
  rcases hh with hh|⟨rfl,hh⟩
  · rw [hy] at ho;exact comps_step_of_arg ho hv.not_gt hh
  rw [step,if_neg (fun hh => T.not_lt_z _ hh.1)]
  exact c1_comps_add_right _ (comps_psi_mem_of hv.not_gt (.inr (.inr (.inl hh)))) _

def Earlier (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i : Nat) :=
  ∀ j, j < M.length → rk true j < rk true i →
    ((CL M j).map ρ.o).Pairwise (fun a b => b ≤ a)

variable (h : Ready M ρ rk i)
include h

theorem output (hh : Earlier M ρ rk i) (hd : d < M.length)
    (hl : rk true d < rk true i) :
    ρ.o d = psi (ρ.v d) (t2B (ρ.v d) ρ (CL M d)) z ∧ ∀ j ∈ CL M d, Single (ρ.o j) := by
  have hr : Ready M ρ rk d := ⟨h.cons,h.rank,hd,
    fun e he hk => h.sub e he (hk.trans hl),fun e he hk => h.out e he (hk.trans hl)⟩
  have hs (j) (hj : j ∈ CL M d) : Single (ρ.o j) :=
    ⟨(hr.child hj).2.2,o_psi_form h.cons (mem_children (cl_mem_children hj)).2⟩
  exact ⟨o_cl_loc h.cons hd (h.sub _ hd (((h.rank _ hd).1).trans hl)) hs (hh d hd hl),hs⟩

theorem carry (I : SInv M) (hi : entry M 2 i = 0) (hh : Earlier M ρ rk i)
    (hf : ColPath M f f') (hl : rk f.1 f.2 < rk true i)
    (hg : Guard M i f'.2) (hc : Carries ρ (ρ.v i) x f') :
    Guard M i f.2 ∧ Carries ρ (ρ.v i) x f := by
  induction hf using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hg,hc⟩
  | @head f c hs _ ih =>
    have hl' := (decreases h.rank hs).trans hl
    obtain ⟨hg',hc'⟩ := ih hl'
    refine ⟨guard I hi hs hl' hg',?_⟩
    cases hs with
    | @counted d e L hd he =>
      obtain ⟨ho,ht⟩ := output h hh hd hl
      have hm := hh d hd hl
      have hem : e ∈ CL M d := by simp [he]
      have hlm := (mem_children (cl_mem_children hem)).2
      obtain ⟨y,hy⟩ := o_psi_sub h.cons hlm
      have hv := (h.rank _ hlm).1.trans hl'
      rw [sf_ot (h.sub _ hlm hv)] at hy
      refine ⟨_,ho,.inl ?_⟩
      rw [he] at ht hm ⊢
      rw [(append_step ht hm hy).1]
      exact pass_step hc' (visible h hg' hv) hy (h.out e hlm hl')
    | @uncounted d hd he =>
      have ho := (output h hh hd hl).1
      rw [he] at ho
      exact ⟨z,ho,.inr ⟨rfl,hc'⟩⟩
    | @upgrade d e hd h₁ h₂ hu =>
      change x ∈ comps _ (ρ.v d)
      rw [upgraded h hd hl h₁ h₂ hu];exact hc'
    | @bump d j k J R K hd h₁ h₂ hch hb hR hk =>
      have hkm := (mem_children (show k ∈ children M j by simp [hk])).2
      exact through_bump h hd hl h₁ h₂ hch hb hR hk
        (carries_out hc' (visible h hg' ((h.rank _ hkm).1.trans hl')))

#print axioms carry
end Walk
end Ytosk.Inverse.Extension

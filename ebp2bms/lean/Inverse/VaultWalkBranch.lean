import Inverse.VaultWalkExit

/-! # Follow the part of a counted subtree above the parent level -/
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

structure Branch (M : Mat) (i j k : Nat) : Prop where
  guard : Guard M i k
  under : Anc0 M j k
  avoid : ∀ d ∈ children M j, col M d = bump M j → ¬ Anc0 M d k

theorem start (h : Ready M ρ rk i) (hs : standard M) (hj : j ∈ CL M i)
    (hv : ρ.v i < ρ.v j) (hn : CL M j ≠ []) : entry M 1 i < entry M 1 j := by
  by_cases h₂ : entry M 2 j = 0
  · by_contra! he
    have hm := (mem_children (cl_mem_children hj)).2
    cases hu : upg M j with
    | some k =>
      rw [upward h hs hj hv hu] at hu
      exact hn (forward hs (cl_mem_children hj) hu).2
    | none =>
      by_cases hz : entry M 1 j = 0
      · rw [(h.cons _ hm).2,vRhs,if_pos hz] at hv;exact T.not_lt_z _ hv
      have I := (sInvXJ_std hs.1 hs.2).1
      obtain ⟨m,hp⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
      have h' := hp
      rw [par1_find,ancL_eq (mem_children_iff.mp (cl_mem_children hj)).2,
        List.find?_cons,decide_eq_false (not_lt_of_ge he)] at h'
      have hl := h.find i h.size (h.rank i h.size).1 _ m he h'
      rw [(h.cons j hm).2,vRhs,if_neg hz,if_pos h₂,hu] at hv
      change _ < sf (add (vOpt ρ (par M 1 j)) one) at hv
      rw [add_one_eq_succ (h.parent_ot hj),sf_ot (isOT_succ (h.parent_ot hj)),hp] at hv
      exact hv.not_ge (succ_le_of_lt hl)
  exact row_two hs hj h₂

theorem branch_start (hj : j ∈ children M i) (h₁ : entry M 1 i < entry M 1 j) :
    Branch M i j j := by
  have hl := (mem_children hj).1.trans (mem_children hj).2
  refine ⟨Guard.down ⟨.refl _,hl,hl,.refl⟩ hj h₁,.refl _,?_⟩
  exact fun d hd _ ha => (mem_children hd).1.not_ge ha.le

theorem Branch.above (hd : Branch M i j k) (hj : j ∈ children M i) (hm : Anc0 M j m) (hk : Anc0 M m k) :
    Branch M i j m := by
  have ha : Anc0 M i m := (anc0_of_child hj).trans hm
  refine ⟨⟨ha,(le1_window (hk.le.trans_lt hd.guard.2.2.1) ha).mpr ?_⟩,hm,
    fun d hh he hx => hd.avoid d hh he (hx.trans hk)⟩
  exact fun y hy hy' hn => (le1_window hd.guard.2.2.1 hd.guard.1).mp hd.guard.2 y hy
    (hy'.trans hk) hn

theorem Branch.child (hd : Branch M i j d) (hk : k ∈ children M d)
    (he : d = j → col M k ≠ bump M j) (hl : entry M 1 i < entry M 1 k) :
    Branch M i j k := by
  refine ⟨hd.guard.down hk hl,hd.under.trans (anc0_of_child hk),?_⟩
  intro m hm hb ha
  by_cases hmk : m = k
  · subst m
    have hx := (mem_children_iff.mp hk).2.symm.trans (mem_children_iff.mp hm).2
    exact he (Option.some.inj hx) hb
  exact hd.avoid _ hm hb (anc0_par ha hmk (mem_children_iff.mp hk).2)

#print axioms start
end Walk
end Ytosk.Inverse.Extension


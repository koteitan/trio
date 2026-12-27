import Inverse.VaultWalkBack

/-! # Track an excessive argument through the two kinds of calls -/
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

structure Run (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i j : Nat) (b : T) : Prop where
  ready : Ready M ρ rk i
  std : standard M
  twins : Twins M ρ
  prev : Earlier M ρ rk i
  child : j ∈ children M i
  rise : entry M 1 i < entry M 1 j
  ceiling : Ceiling (ρ.v j) b

def Trace (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i j : Nat) (b : T) (n : Nat) :=
  ∀ (f : Bool) k, Branch M i j k → rk f k < n → rk f k < rk true i →
    Hidden (ρ.v i) (ρ.v j) b (valB ρ f k) → Back M ρ rk i j b

namespace Run
variable (R : Run M ρ rk i j b)
include R

theorem side (hq : q ∈ children M i) (hjq : j ≤ q)
    (h₁ : entry M 1 i < entry M 1 q) (h₂ : entry M 2 q = 1)
    (hr : rk false q < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.v q)) :
    Back M ρ rk i j b := by
  have X := (sInvXJ_std R.std.1 R.std.2).1
  have hv : ρ.v q ≤ ρ.v j := by
    rcases lt_or_eq_of_le hjq with hl|rfl
    · exact twins_le X R.twins R.child hq hl h₁ h₂
    exact le_rfl
  have hl := hv.trans_lt (lt_Om_self _)
  have hb : Below (ρ.v q) b := ⟨hl.trans_le R.ceiling.whole,
    fun t ht => hl.trans_le (R.ceiling.each t ht)⟩
  obtain ⟨q',d,k,hk⟩ := returns R.ready R.std R.twins hq h₁ h₂ hr hb hx.excess
  have hg' := (branch_start hk.sibling hk.raised).guard
  refine ⟨d,k,⟨hg'.down hk.bumpChild (by rw [bump_e1 hk.shape];exact hk.raised),hk.grand,
    ?_,q',hk.sibling,hjq.trans hk.after,anc0_of_child hk.bumpChild,fun _ => ⟨hk.shape,hk.bumpChild⟩⟩,
    hk.early.trans (hk.old.trans_lt hr),hk.same,hk.cmp⟩
  have := X.r1s _ _ (mem_children_iff.mp hk.sibling).2
  have := hk.small
  omega

theorem step (ih : Trace M ρ rk i j b n) (hd : Branch M i j d) (hk : k ∈ children M d)
    (he : d = j → col M k ≠ bump M j) (hr : rk true k < n) (hl : rk true k < rk true i)
    (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.o k)) : Back M ρ rk i j b := by
  rcases lt_or_ge (entry M 1 i) (entry M 1 k) with hw|hw
  · exact ih true k (hd.child hk he hw) hr hl hx
  exact on_exit R.ready R.std R.twins R.child hd hk hl hw hx

theorem out (ih : Trace M ρ rk i j b (rk true k)) (hk : Branch M i j k)
    (hr : rk true k < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.o k)) :
    Back M ρ rk i j b := by
  have h := R.ready
  have hm := hk.guard.2.2.1
  obtain ⟨ho,hs⟩ := output h R.prev hm hr
  have hl := (h.rank _ hm).1
  rw [ho,Hidden] at hx
  rcases hx with ⟨_,hv,hb⟩|⟨ha,hx|hx⟩|hx
  · by_cases hn : CL M k = []
    · rw [hn] at hb
      exact ((z_lt_psi _ _ _).trans_le R.ceiling.whole).not_ge hb |>.elim
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨X,J⟩ := sInvXJ_std R.std.1 R.std.2
    exact (hv.not_ge (hk.floor X R.child R.rise h J (hl.trans hr) ⟨d,cl_mem_children hd⟩)).elim
  · exact ih false k hk hl (hl.trans hr) hx
  · obtain ⟨d,hd,hx⟩ := hidden_list ha hs (R.prev k hm hr) hx
    have hc : Counted M k d := of_decide_eq_true (List.mem_filter.mp hd).2
    have hv := (h.rank k hm).2.1 d (cl_mem_children hd) hc.1 hc.2
    exact R.step ih hk (cl_mem_children hd) (by rintro rfl;exact hc.1) hv (hv.trans hr) hx
  exact False.elim hx

#print axioms out
end Run
end Walk
end Ytosk.Inverse.Extension


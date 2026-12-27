import Inverse.VaultWalkRun

/-! # All paths of hidden components lead to a first return -/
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

namespace Run
variable (R : Run M ρ rk i j b)
include R

theorem index (ih : Trace M ρ rk i j b (rk false k)) (hk : Branch M i j k)
    (hr : rk false k < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.v k)) :
    Back M ρ rk i j b := by
  have h := R.ready
  have X := (sInvXJ_std R.std.1 R.std.2).1
  have I := X.toSInv
  have hm := hk.guard.2.2.1
  have he := hk.rise R.child
  have h₁ : entry M 1 k ≠ 0 := by omega
  have rank := (h.rank k hm).2.2 h₁
  rcases hidden_index h R.ceiling hm hr hx with ⟨m,hp,hg⟩|⟨q,hu,hg⟩|⟨d,g,hd,hb,hh,hg⟩
  · rcases hk.parent R.child hp with rfl|hm'
    · obtain ⟨x,hx,_⟩ := hg.excess
      rw [comps_nil_of_le (h.sub _ h.size (h.rank _ h.size).1) le_rfl] at hx
      contradiction
    exact ih false m hm' (rank.1 _ hp) ((rank.1 _ hp).trans hr) hg
  · obtain ⟨m,hp,hq,heq,hh⟩ := upg_facts hu
    have hq' := mem_children_iff.mpr ⟨upg_lt hm hu,hq⟩
    have h₂ : entry M 2 k = 0 := by have := X.z2 k;have := (upg_e12 hu).2;omega
    have hl := rank.2.1 h₂ q hu
    have h₃ : entry M 1 i < entry M 1 q := by omega
    rcases hk.parent R.child hp with hmi|hm'
    · subst m
      have hv : entry M 2 q = 1 := by
        obtain ⟨_,_,_,hcol,_⟩ := upg_spec hu
        have := e2_of_col hcol;have := X.z2 q;omega
      have hjq : j ≤ q := by
        rcases hh with hh|⟨ha,hlt⟩
        · have := hk.under.le;omega
        rcases anc0_total hk.under ha with hqj|hqj
        · exact hqj.le
        by_cases he' : q = j
        · rw [he']
        have := (anc0_par hqj he' (mem_children_iff.mp R.child).2).le
        have := (mem_children hq').1;omega
      exact R.side hq' hjq h₃ hv (hl.trans hr) hg
    have hn : m = j → col M q ≠ bump M j := by
      intro h he'
      subst m
      have := par1_entry_lt hp
      have := bump_e1 he'
      omega
    exact ih false q (hm'.child hq' hn h₃) hl (hl.trans hr) hg
  have h₂ := I.bumpE2 k d hd hb
  by_cases he' : k = j
  · subst k;exact R.side R.child le_rfl R.rise h₂ hr hx
  have hd' := hk.child hd (fun h => (he' h).elim) (by rw [bump_e1 hb];exact he)
  have hl := rank.2.2 (by omega) d hd hb g hh
  have hjd := hk.under.le.trans_lt (mem_children hd).1
  exact R.step ih hd' hh (by intro h;omega) hl (hl.trans hr) hg

theorem trace : Trace M ρ rk i j b (rk true i) := by
  suffices ∀ n, Trace M ρ rk i j b n from this _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f k hk hl hr hx
    cases f
    · exact R.index (ih _ hl) hk hr hx
    exact R.out (ih _ hl) hk hr hx

#print axioms trace
end Run
end Walk
end Ytosk.Inverse.Extension


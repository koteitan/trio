import Inverse.VaultLocalPropagate

/-! # The copy root always contributes a nonzero argument -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Local
open ALbE LB
variable (h : Case M r L)
include h

theorem source : Cut M r :=
  ⟨by have := h.len;omega,h.heights.1,
    fun i hi hl => anc0_between h.anc i hi (by have := h.len;omega),h.std⟩

theorem first_child : r+1 ∈ children M r ∧ Counted M r (r+1) := by
  have hl : r+1 < M.length := by have := h.pos;have := h.len;omega
  have hp := (source h).below _ (by omega : r < r+1) hl
  have he : r+1 ∈ children M r :=
    mem_children_iff.mpr ⟨hl,(par0_spec _).mpr ⟨by omega,hp,by intros;omega⟩⟩
  refine ⟨he,fun hb => ?_,?_⟩
  · have ht := h.inv.bumpE2 _ _ he hb
    rw [h.heights.1] at ht
    contradiction
  rintro ⟨hu,ht⟩
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hu
  have hx : upg M i = some (r+1) := by simpa using hi
  have hri : r+1 = i+1 := by by_contra hh;rw [h.inv.uat i _ hx hh] at ht;contradiction
  rw [show i=r by omega] at hx
  obtain ⟨m,hm,_,hc,_⟩ := upg_spec hx
  have := anc0_e0_lt (anc0_of_par M 1 m r hm) (par_lt _ _ _ _ hm).ne
  rw [e0_of_col hc] at hp
  omega

theorem argument : ∃ b, (valuation M).o r = psi (sf ((valuation M).v r)) b z ∧ b ≠ z :=
  o_arg_ne_z (consistent h.std.1 h.std.2) (source h).size (first_child h).1 (first_child h).2

theorem recut (hn : 2 ≤ n) : Cut (expand M n) r := by
  have hc := h.cut hn
  have ha := anc0_of_par (expand M n) 1 r (r+L) (h.parent hn)
  have hp := h.pos
  refine ⟨lt_trans (by omega) hc.size,?_,?_,h.standard_step n⟩
  · obtain ⟨d,e,_,_,hd,he⟩ := h.delta
    rw [h.step hd he,entry_gexp_pre h.len (by omega) 2 (by omega),h.heights.1]
  intro j hj hl
  rcases le_or_gt j (r+L) with hi|hi
  · exact anc0_between ha _ hj hi
  exact (anc0_e0_lt ha (by omega)).trans (hc.below _ hi hl)

theorem before (hn : 2 ≤ n) :
    Socket.Partial (M.take (r+1)) r (valuation (expand M n)) := by
  have ht := (recut h hn).partial_read
  have hh : (expand M n).take (r+1) = M.take (r+1) := by
    obtain ⟨d,e,_,_,hd,he⟩ := h.delta
    have he' := congrArg (List.take (r+1)) (gexp_take_x (d0:=d) (d1:=e) h.len (by omega : 1 ≤ n))
    rw [h.step hd he]
    simpa only [List.take_take,Nat.min_eq_left (show r+1 ≤ r+L by have := h.pos;omega)] using he'
  rwa [hh] at ht

#print axioms argument
#print axioms before
end Local
end Ytosk.Inverse.ThirdRow


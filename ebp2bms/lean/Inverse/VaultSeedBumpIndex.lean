import Inverse.VaultSeedBumpValue

/-! # A comparison at the last grandchild suffices at every high bump -/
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

variable {G : T} (H : Context M P p r q d G rk)
include H


theorem Context.bumpIndex {J R K : List Nat} (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (h₂ : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k])
    (hpair : PairOT ((valuation M).v r) G ((valuation M).o k) ((valuation P).o k)) :
    TipRoute M P r i G := by
  have hj : j ∈ children M i := by simp [hch]
  have hkm : k ∈ children M j := by simp [hk]
  have hjb := H.via hi hh hj hb
  have hiq := H.before hi.under
  have hjq := H.before hjb.under
  have hkq := H.before (hjb.under.trans (anc0_of_child hkm))
  have hip := hiq.trans (par_lt _ _ _ _ H.parL)
  have hn : d ≠ i := by intro h;subst i;exact lt_irrefl _ hh
  obtain ⟨m,hp,_⟩ := par1_near hi.under hn hh
  have he := H.parentFixed hi hh hp
  have ha := H.frozenBumps (A:=J) hi hh (fun e h => by simp [hch,h])
  have hc := H.frozenKids (A:=K) hi hh hj hb (fun e h => by simp [hk,h])
  have hj₂ : entry M 2 j ≠ 0 := by rw [e2_of_col hb];omega
  have hK : K.map (valuation P).o = K.map (valuation M).o := by
    apply List.map_congr_left
    intro e he
    have hek := (sib_order (children_sorted _ _) hk).1 e he
    exact H.toFork.past hjq hkm (by simp [hk,he]) hkq hek hj₂ (.refl _) (hek.trans hkq)
  have hR' (e) (he : e ∈ R) : col P e ≠ bump P i :=
    mt (H.toFork.sameBump hiq (H.before (hi.under.trans
      (anc0_of_child (show e ∈ children M i by simp [hch,he]))))).mp (hR e he)
  have ho := H.rightGood.ot_v i (by have := H.right.len;omega)
  unfold TipRoute
  apply Route.index ho
  all_goals
    rw [calc_bump (consistent H.right.std.1 H.right.std.2) H.rightGood
      ((H.parent hip _).trans hp) (by rwa [H.row hip]) ((H.childList hiq).trans hch)
      ((H.toFork.sameBump hiq hjq).mpr hb) hR' ((H.childList hjq).trans hk),
      H.same_parent hip hp,H.sameBumps hi h₂ hch,hK]
    have hm := ((hpair.powerSum H.basis hc.1 hc.2).powerSum H.basis ha.1 ha.2).plus H.basis he.1 he.2
  · exact hm.2
  rw [calc_bump H.ready.cons H.leftGood hp h₂ hch hb hR hk]
  exact hm.1.1

#print axioms Context.bumpIndex

end Indirect
end Ytosk.Inverse.ThirdRow


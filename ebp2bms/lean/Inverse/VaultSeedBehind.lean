import Inverse.VaultSeedVisible

/-! # The parent and all earlier grandchildren supply fixed terms -/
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


def Stays (V G a : T) := isOT a = true ∧ sh V (level V G) a = a

theorem Context.parentFixed (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (hp : par M 1 i = some m) :
    Stays ((valuation M).v r) G ((valuation M).v m) := by
  have hn : d ≠ i := by intro h;subst i;exact lt_irrefl _ hh
  obtain ⟨m',hp',_,ha⟩ := par1_near hi.under hn hh
  rw [hp] at hp';cases hp'
  have hm := hi.above (cl_mem_children H.front.mem) ha (anc0_of_par M 1 _ _ hp)
  have ho := H.leftGood.ot_v _ hm.guard.2.2.1
  refine ⟨ho,?_⟩
  by_cases hl : (valuation M).v r < lev ((valuation M).v m)
  · rw [← shf_eq_sh H.basis.root H.basis.ot H.small hl]
    apply (H.fixed m ⟨H.sight hm,?_⟩).2 (H.visible hm)
    intro a _ he
    exact no_par1_of_e2 H.left.inv.z1c hi.guard.2.2.1 (e2_of_col he) hp
  exact sh_fix ho hl

theorem Context.via (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (hj : j ∈ children M i) (hb : col M j = bump M i) :
    Extension.Walk.Branch M r d j := by
  apply hi.child hj
  · rintro rfl;exact (lt_irrefl _ hh).elim
  rw [e1_of_col hb]
  exact hi.rise (cl_mem_children H.front.mem)

theorem Context.grand (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (hj : j ∈ children M i) (hb : col M j = bump M i)
    (hk : k ∈ children M j) : Seen M r q k := by
  have ha := H.via hi hh hj hb
  have hc := H.sight ha
  have hp := (mem_children_iff.mp hk).2
  refine ⟨⟨hc.1.trans (mem_children hk).1,H.before (ha.under.trans (anc0_of_child hk)),?_⟩,?_⟩
  · intro m hm hmk hne
    by_cases he : m = j
    · subst m;exact H.visible ha
    exact hc.2.2 _ hm (anc0_par hmk hne hp) he
  intro a he hb'
  rw [hp] at he;cases he
  obtain ⟨X,J⟩ := sInvXJ_std H.left.std.1 H.left.std.2
  have := T2SrcQuiet.bump_grandchild_e2_zero X J hj hb hk
  have := e2_of_col hb'
  omega

#print axioms Context.grand

end Indirect
end Ytosk.Inverse.ThirdRow


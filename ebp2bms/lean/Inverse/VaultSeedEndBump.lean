import Inverse.VaultSeedOutput

/-! # A high bump returns to a smaller output call within the same branch -/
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


def EarlierAnswers (M P : Mat) (r q d : Nat) (G : T) (rk : Bool → Nat → Nat) (n : Nat) :=
  ∀ k, rk true k < n → Line M r q d k → Answer M P r d k G

theorem Context.highBump (hi : Extension.Walk.Branch M r d i)
    (hh : entry M 1 d < entry M 1 i) (h₂ : entry M 2 i ≠ 0)
    (hw : ColPath M (false,i) (false,q)) (hl : rk false i < n) (hn : n < rk true r)
    (ih : EarlierAnswers M P r q d G rk n) : TipRoute M P r i G := by
  rcases hw.cases_head with he|⟨f,hf,hg⟩
  · cases he;exact ((H.before hi.under).ne rfl).elim
  have hr := (decreases H.ready.rank hf).trans hl
  cases hf with
  | upgrade => contradiction
  | @bump _ j k J R K _ _ _ hch hb hR hk =>
    have hj : j ∈ children M i := by simp [hch]
    have hkm : k ∈ children M j := by simp [hk]
    have ha := H.via hi hh hj hb
    have hs := H.grand hi hh hj hb hkm
    have he := end_guard H.ready H.left.inv (Extension.Walk.root H.left.inv H.qmem H.jump).1
      hg (hr.trans hn) H.guard
    have hk' : Line M r q d k :=
      ⟨ha.child hkm (by have := (mem_children hj).1;have := hi.under.le;omega)
        (he.rise hs.1.1.ne'),hg,hs⟩
    exact H.bumpIndex hi hh h₂ hch hb hR hk (H.pairOut hk' (hr.trans hn) (ih k hr hk'))

#print axioms Context.highBump

end Indirect
end Ytosk.Inverse.ThirdRow


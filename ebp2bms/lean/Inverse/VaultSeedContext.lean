import Inverse.VaultSeedNormalize

/-! # The two evaluations share all shift data before q -/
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

def Seen (M : Mat) (r q i : Nat) := TVis M (valuation M) r q i ∧ TNB M i

structure Context (M P : Mat) (p r q d : Nat) (G : T) (rk : Bool → Nat → Nat) : Prop
    extends Fork M P p r q where
  front : Front M r q d
  leftGood : Good3 M (valuation M)
  rightGood : Good3 P (valuation P)
  ready : Ready M (valuation M) rk r
  qmem : q ∈ children M r
  jump : upg M (q-1) = some q
  qm : (valuation M).v q = target ((valuation M).v r) G
  qp : (valuation P).v q = level ((valuation M).v r) G
  small : (valuation M).v r < level ((valuation M).v r) G
  large : level ((valuation M).v r) G < target ((valuation M).v r) G
  high : ∀ j ∈ children M r, j < q → level ((valuation M).v r) G < (valuation M).v j
  ot : isOT G = true
  limit : ¬ (valuation M).v r < lev (omega G)
  fixed : ∀ i, Seen M r q i →
    let V := (valuation M).v r
    let S := level V G
    sh V S ((valuation M).o i) = (valuation M).o i ∧
    (V < (valuation M).v i → shf V S ((valuation M).v i) = (valuation M).v i)
  rootFixed : sh ((valuation M).v r) (level ((valuation M).v r) G) (input M r) = input M r

structure Line (M : Mat) (r q d i : Nat) : Prop where
  branch : Extension.Walk.Branch M r d i
  walk : ColPath M (true,i) (false,q)
  seen : Seen M r q i

variable {G : T} (H : Context M P p r q d G rk)
include H

theorem Context.guard : Guard M r q := by
  have he := (Extension.Walk.root H.left.inv H.qmem H.jump).2.2
  exact ⟨anc0_of_child H.qmem,le1_par1_up ⟨H.ready.size,H.ready.size,.refl⟩ he (mem_children H.qmem).2⟩

omit H in
theorem direct_seen (hj : j ∈ CL M r) (hj' : j < q) : Seen M r q j := by
  have hm := cl_mem_children hj
  refine ⟨⟨(mem_children hm).1,hj',?_⟩,?_⟩
  · intro a ha hanc hn
    exact ha.not_ge (anc0_par hanc hn (mem_children_iff.mp hm).2).le |>.elim
  intro a he;rw [(mem_children_iff.mp hm).2] at he;cases he
  exact (of_decide_eq_true (List.mem_filter.mp hj).2).1

theorem Context.first : Line M r q d d :=
  ⟨H.front.lane.branch,H.front.path,direct_seen H.front.mem H.front.before⟩

#print axioms Context.first

end Indirect
end Ytosk.Inverse.ThirdRow


import Inverse.VaultWalkFloor

/-! # A return is the first drop to the parent row in this branch or a later one -/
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

def Reentry (M : Mat) (i j d k : Nat) :=
  Guard M i d ∧ k ∈ children M d ∧ entry M 1 k ≤ entry M 1 i ∧
  ∃ q ∈ children M i, j ≤ q ∧ Anc0 M q d ∧ (q ≠ j → col M d = bump M q ∧ d ∈ children M q)

def Back (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i j : Nat) (b : T) :=
  ∃ d k, Reentry M i j d k ∧ rk true k < rk true i ∧ ρ.v k = ρ.v i ∧ psi (ρ.v i) b z ≤ ρ.o k

theorem ReturnAt.back (X : SInvX M) (hr : rk false j < rk true i)
    (hk : ReturnAt M ρ rk i j q d k b) :
    Back M ρ rk i j b := by
  have hg := (branch_start hk.sibling hk.raised).guard
  have hgd := hg.down hk.bumpChild (by rw [bump_e1 hk.shape];exact hk.raised)
  have hl := X.r1s q i (mem_children_iff.mp hk.sibling).2
  refine ⟨d,k,⟨hgd,hk.grand,by have := hk.small;omega,
    q,hk.sibling,hk.after,anc0_of_child hk.bumpChild,fun _ => ⟨hk.shape,hk.bumpChild⟩⟩,
    hk.early.trans (hk.old.trans_lt hr),hk.same,hk.cmp⟩

theorem on_exit (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hj : j ∈ children M i) (hd : Branch M i j d) (hk : k ∈ children M d)
    (hr : rk true k < rk true i) (hl : entry M 1 k ≤ entry M 1 i)
    (hh : Hidden (ρ.v i) s b (ρ.o k)) : Back M ρ rk i j b := by
  have hm := (mem_children hk).2
  have hdi := ((mem_children hj).1.trans_le hd.under.le).ne'
  have hv := exit_le h hs ht hd.guard hdi hk ((h.rank _ hm).1.trans hr) hl
  exact ⟨d,k,⟨hd.guard,hk,hl,j,hj,le_rfl,hd.under,fun h => (h rfl).elim⟩,
    hr,excess_output h hm hr hv hh.excess⟩

theorem Branch.parent (hj : j ∈ children M i) (hk : Branch M i j k) (hp : par M 1 k = some m) :
    m = i ∨ Branch M i j m := by
  obtain ⟨m',hp',hl⟩ := le1_par1_down hk.guard.2 ((mem_children hj).1.trans_le hk.under.le).ne'
  rw [hp] at hp';cases hp'
  have hmk := anc0_of_par M 1 _ _ hp
  rcases anc0_total hmk hk.under with hm|hm
  · by_cases h : m = j
    · subst m;exact .inr (hk.above hj (.refl _) hmk)
    exact .inl (anc0_antisymm (anc0_par hm h (mem_children_iff.mp hj).2) (row_one hl))
  exact .inr (hk.above hj hm hmk)

#print axioms on_exit
end Walk
end Ytosk.Inverse.Extension


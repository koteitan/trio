import Inverse.VaultRecurrence

/-! # A cut of standard terms computed on the fixed matrices M[1], M[2], M[3] -/
namespace Ytosk.Inverse.Recurrence
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Vault.Replay

def Limit (f : Nat → T) (t : T) : Prop :=
  isOT t = true ∧ ∀ x, isOT x = true → (x < t ↔ ∃ n, x < f n)

theorem unique {f : Nat → T} (ha : Limit f a) (hb : Limit f b) : a = b := by
  exact le_antisymm (le_of_not_gt (fun h => lt_irrefl b ((hb.2 _ hb.1).mpr ((ha.2 _ hb.1).mp h))))
    (le_of_not_gt (fun h => lt_irrefl a ((ha.2 _ ha.1).mpr ((hb.2 _ ha.1).mp h))))

section
variable (h : Fixed.Large D.1) (ih : Earlier D)
include h ih

theorem kids (n : Nat) : Correct (trio.step D n) :=
  BMRank.of_tree (ih _ (.single ⟨h.atomic.1,n,rfl⟩))

theorem increasing : StrictMono (fun n => evaluate (expand D.1 n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have a := kids h ih n
  have b := kids h ih (n+1)
  exact (BMRank.value_lt a.1 b.1).mp (by
    rw [← a.2,← b.2]
    exact strict_steps h.atomic.1 h.last n)

theorem series : StrictMono (sequence D.1) ∧ ∀ n, isOT (sequence D.1 n) = true := by
  constructor
  · intro i j hij
    rw [← large D.2 h,← large D.2 h]
    exact increasing h ih (by omega : i+3 < j+3)
  intro n
  rw [← large D.2 h]
  exact (kids h ih (n+3)).1

theorem limit_iff : Correct D ↔ Limit (sequence D.1) (evaluate D.1) := by
  have hs := increasing h ih
  constructor
  · intro hc
    refine ⟨hc.1,fun x hx => ⟨fun hl => ?_,?_⟩⟩
    · obtain ⟨n,hn⟩ := BMRank.covers hc h.atomic.1 (kids h ih) hx hl
      refine ⟨n,?_⟩
      rw [← large D.2 h]
      exact hn.trans_lt (hs (by omega : n < n+3))
    rintro ⟨n,hn⟩
    rw [← large D.2 h] at hn
    exact hn.trans (BMRank.step_lt hc (kids h ih (n+3)) ⟨h.atomic.1,n+3,rfl⟩)
  intro hl
  have ho : isOT ((valuation D.1).o 0) = true := by
    rw [← Weak.atomic_root h.atomic D.2.1 D.2.2];exact hl.1
  have hv := atom (consistent D.2.1 D.2.2) h.atomic D.2.1 D.2.2 ho
  apply BMRank.of_tree
  refine .node (fun n => evaluate (expand D.1 n)) D.2.1 D.2.2
    (by rw [hv.value D.2.1 D.2.2];exact hv)
    (fun n _ => ih (trio.step D n) (.single ⟨h.atomic.1,n,rfl⟩)) ?_ ?_
  · intro n _
    apply (hl.2 _ (kids h ih n).1).mpr
    refine ⟨n,?_⟩
    rw [← large D.2 h]
    exact hs (by omega : n < n+3)
  intro x hx ht
  obtain ⟨n,hn⟩ := (hl.2 x hx).mp ht
  rw [← large D.2 h] at hn
  exact ⟨n+3,hn.le⟩
end

theorem complete_iff :
    Complete ↔ ∀ M, standard M → Fixed.Large M → Rise.outsideThird M = true →
      Limit (sequence M) (evaluate M) := by
  constructor
  · intro hc M hs hl _
    let D : trio.State := ⟨M,hs⟩
    exact (limit_iff hl (earlier hc D)).mp (BMRank.complete_iff.mp hc D)
  intro hall
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn ((limit_iff hc.regular.toLarge ih).mpr
    (hall _ D.2 hc.regular.toLarge (Rise.outsideThird_of hc hd ih hn)))

#print axioms series
#print axioms limit_iff
#print axioms complete_iff
end Ytosk.Inverse.Recurrence

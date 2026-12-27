import Inverse.WeakCore

/-! # Epsilon indices of regular matrices from their BM4 children -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Googology Googology.Notation.ExBuchholz
open Epsilon (Points number number_rank)
open BMRank (rank Correct)
variable {A : trio.State} {X Y : Points}

def point (h : Fixed.Regular A.1) : Points := ⟨A,h.toLarge⟩

def branch (h : Fixed.Regular A.1) (n : Nat) : Points :=
  ⟨trio.step A (n+2),h.child ((sInvX_std' A.2.1).resolve_left A.2.2) (by omega : 2 ≤ n+2)⟩

theorem number_lt : number X < number Y ↔ rank X.1 < rank Y.1 := by
  rw [number_rank,number_rank,Ord.eps_strictMono.lt_iff_lt]

theorem branch_lt (h : Fixed.Regular A.1) (n : Nat) :
    number (branch h n) < number (point h) :=
  number_lt.mpr (BMRank.decrease ⟨h.atomic.1,n+2,rfl⟩)

theorem branch_strict (h : Fixed.Regular A.1) (n : Nat) :
    number (branch h n) < number (branch h (n+1)) := by
  have hl := h.length
  have hg := (Snoc.larger_child h.atomic hl (h.free _ (by omega : A.1.length-1 < A.1.length)) (n+2)).2
  exact number_lt.mpr (BMRank.lt (Snoc.strict_prefix (branch h n).2.atomic.1
    (expansion_prefix A.1 (Nat.le_succ (n+2))) hg))

theorem number_cofinal (h : Fixed.Regular A.1) {d : Ordinal.{0}}
    (hd : d < number (point h)) : ∃ n, d < number (branch h n) := by
  have hh := Ord.eps_strictMono hd
  rw [← number_rank] at hh
  change Ord.eps d < rank A at hh
  rw [BMRank.eqn A h.atomic.1,Ordinal.lt_iSup_iff] at hh
  obtain ⟨n,hn⟩ := hh
  refine ⟨n+1,lt_of_le_of_lt ?_ (branch_strict h n)⟩
  apply Ord.eps_strictMono.le_iff_le.mp
  rw [← number_rank]
  exact (Order.lt_succ_iff.mp hn).trans (BMRank.le (expansion_reach A (by omega : n ≤ n+2)))

theorem number_sup (h : Fixed.Regular A.1) :
    number (point h) = ⨆ n, number (branch h n) := by
  refine le_antisymm (le_of_not_gt fun he => ?_) (Ordinal.iSup_le fun n => (branch_lt h n).le)
  obtain ⟨n,hn⟩ := number_cofinal h he
  exact hn.not_ge (Ordinal.le_iSup (fun n => number (branch h n)) n)

theorem number_limit (h : Fixed.Regular A.1) : Order.IsSuccLimit (number (point h)) := by
  refine ⟨fun hm => (branch_lt h 0).not_ge (hm (branch_lt h 0).le),
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro d hd
  obtain ⟨n,hn⟩ := number_cofinal h hd
  exact (Order.succ_le_of_lt hn).trans_lt (branch_lt h n)

def LimitIndex (A : trio.State) :=
  ∃ d : Ordinal.{0}, Order.IsSuccLimit d ∧ rank A = Ord.eps d

theorem critical_iff : Critical A ↔ TRIO.seqlex Fan.summit.1 A.1 ∧ LimitIndex A := by
  constructor
  · rintro ⟨h,hu⟩
    exact ⟨hu,number (point h),number_limit h,number_rank (point h)⟩
  rintro ⟨hu,d,hd,he⟩
  have hl : Fixed.Large A.1 := (Epsilon.iff_large A).mp (by
    unfold Epsilon.Fixed
    rw [he,Ord.opow_eps])
  refine ⟨⟨hl,fun hz => ?_⟩,hu⟩
  obtain ⟨B,hr,ha,hf,hb⟩ := split_diag hl.atomic hl.free hl.length hz
  have hlt := (BMRank.decrease hr).trans_eq he
  have hn : 2 ≤ B.1.length := by
    by_contra! hlen
    have hp := List.length_pos_iff.mpr ha.1
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp (show B.1.length = 1 by omega)
    have hh := Principal.head B
    rw [hc] at hh
    change c = (0,0,0) at hh
    rw [hb,hc,hh] at hu
    change TRIO.seqlex [(0,0,0),(1,1,1),(2,1,0),(2,0,0)] [(0,0,0),(1,1,0)] at hu
    simp [TRIO.seqlex,TRIO.collt] at hu
  let Y : Points := ⟨B,ha,hf,hn⟩
  let Z : Points := ⟨A,hl⟩
  have he' : number Z = d := Ord.eps_strictMono.injective ((number_rank Z).symm.trans he)
  rw [Epsilon.number_step Y Z hb] at he'
  exact (hd.succ_lt (Ord.eps_strictMono.lt_iff_lt.mp ((number_rank Y).symm.trans_lt hlt))).ne he'

theorem complete_iff_limit : Complete ↔ ∀ A, Earlier A → TRIO.seqlex Fan.summit.1 A.1 →
    LimitIndex A → Correct A := by
  rw [complete_iff]
  exact ⟨fun h A ih hu hl => h A ih (critical_iff.mpr ⟨hu,hl⟩),
    fun h A ih hc => h A ih (critical_iff.mp hc).1 (critical_iff.mp hc).2⟩

#print axioms number_sup
#print axioms number_limit
#print axioms critical_iff
#print axioms complete_iff_limit
end Ytosk.Inverse.Weak

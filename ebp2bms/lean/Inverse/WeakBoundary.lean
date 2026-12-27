import Inverse.WeakStrong

/-! # Reduction to limits of (110)(210) intervals -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Cap
open Copies (Prefix)
variable {R N : Mat}

theorem Boundary.next (h : Boundary A) : Boundary h.cap := by
  have hc : Clean (limit A.1) := by
    intro Q hn hl hu
    rcases TRIO.seqlex_total Q A.1 with rfl|hq|hq
    · exact seqlex_irrefl _ hu
    · exact h.clean Q hn hq (TRIO.seqlex_trans (Peel.lex.mp h.lt) hu)
    exact seqlex_irrefl _ (TRIO.seqlex_trans hu (Gap.upper ⟨hq,hl⟩))
  have hh := h.above.trans h.lt.le
  have ha : Atomic h.cap.1 := Low.limit_atomic h.large.atomic
  refine ⟨large_of_above hh ha.1 ha ?_,hc,hh⟩
  change Free (limit A.1)
  intro i hi
  rw [Low.length] at hi
  rcases lt_trichotomy i A.1.length with hl|rfl|hl
  · rw [← col_take _ hl,Low.limit,diag,List.append_assoc,List.take_left]
    exact h.large.free _ hl
  · rw [Low.at_base];decide
  rw [show i = A.1.length+1 by omega,Low.at_end];decide

def Pending (A : trio.State) := Boundary A ∧ rank Fan.summit < rank A ∧
  ∀ B : trio.State, ∀ g : Boundary B, rank B < rank A → rank g.cap < rank A

theorem pending_iff : Pending A ↔ Boundary A ∧ rank Fan.summit < rank A ∧
    ¬ ∃ B : trio.State, ∃ g : Boundary B, A = g.cap := by
  constructor
  · rintro ⟨h,hu,hl⟩
    refine ⟨h,hu,?_⟩
    rintro ⟨B,g,rfl⟩
    exact lt_irrefl _ (hl B g g.lt)
  rintro ⟨h,hu,hn⟩
  exact ⟨h,hu,fun B g hl => (g.separate h hl).lt_of_ne
    (fun he => hn ⟨B,g,Common.injective he.symm⟩)⟩

theorem Pending.critical (h : Pending A) : Critical A :=
  ⟨h.1.regular,Peel.lex.mp h.2.1⟩

theorem all (H : ∀ A, Earlier A → Pending A → Certified A.1) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  have hu : rank Fan.summit < rank A := Peel.lex.mpr hc.2
  by_cases hn : Clean A.1
  · have h : Boundary A := ⟨hc.1.toLarge,hn,hu.le⟩
    by_cases he : ∃ B : trio.State, ∃ g : Boundary B, A = g.cap
    · obtain ⟨B,g,rfl⟩ := he
      exact g.extend (ih B (BMRank.rank_lt_iff.mp g.lt))
    exact H A ih (pending_iff.mpr ⟨h,hu,he⟩)
  obtain ⟨B,g,hb,hl⟩ := cover hc.1.toLarge hu.le hn
  have ht := g.extend (ih B (BMRank.rank_lt_iff.mp hb))
  exact ht.path g.cap rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  apply BMRank.certified_of_rank ih hc.1.large.atomic
  · rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact he

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending A → Remaining.At A.1 := by
  refine ⟨fun h A ih hc => Weak.bounds_iff.mp h A ih hc.critical,fun h => ?_⟩
  apply Forest.complete
  apply all
  intro A ih hc
  have hb := h A ih hc
  apply certify ih hc.1.large.atomic _ hb
  rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact hb.1

#print axioms Boundary.next
#print axioms rank_iff
#print axioms bounds_iff
end Cap
end Ytosk.Inverse.Weak

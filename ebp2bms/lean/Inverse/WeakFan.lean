import Inverse.WeakZeta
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

open Googology Googology.Notation.ExBuchholz Ordinal
open Epsilon (Points number number_rank)
open Low (put series)
open scoped Ordinal
variable {X Y : Points} {α β : Ordinal.{0}}


set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem fan_high : Gaps.High Fan.summit.1 := by
  have he : Snoc.arg Fan.summit.1 = Mountain.upper (app Lift.W one) := by decide
  have hl : ∀ x, Low.Large Fan.summit.1 x := by
    intro x q hq
    rw [he] at hq
    rw [show q = Mountain.upper (app Lift.W one) from List.mem_singleton.mp hq]
    exact (psi_lt_psi_z_iff.mpr (.inl (by decide : one < wT))).le
  have hs : Graft.Seed Fan.summit.1 (Snoc.arg Fan.summit.1) :=
    ⟨fan_regular.atomic,by rw [he];exact fan_base.tree,by rw [he];decide,fan_base.high⟩
  exact ⟨⟨⟨⟨hs,fun k => hl (natT k)⟩,hl,Locate.accepts_iff.mp (by decide),fan_cap⟩,
    by rw [he];decide,by decide,by decide⟩,by rw [he];decide⟩

def top : trio.State :=
  ⟨Badge.limit Fan.summit.1,Locate.accepts_iff.mp (by decide)⟩

theorem top_tree : Tree top.1 (Badge.ceiling (Snoc.arg Fan.summit.1)) :=
  Badge.tree fan_high top.2


theorem top_gt : rank Fan.summit < rank top :=
  Peel.lex.mpr (Search.lex_iff.mp (by decide))

theorem top_clean : Clean top.1 := by
  intro Q hQ hl hu
  obtain ⟨R,he,hn,hh⟩ := Gap.suffix ⟨hl,hu⟩
  have hb : Q.length < 7 := Gap.short ⟨hl,hu⟩
  have h0 := List.length_pos_iff.mpr hQ
  by_cases h4 : Q.length = 4
  · have hq : Q = top.1.take 4 := by rw [he,← h4,List.take_left]
    rw [hq] at hu
    exact (show ¬ TRIO.seqlex top.1 (limit (top.1.take 4)) from
      fun e => Bool.false_ne_true (Search.lex_iff.mpr e)) hu
  obtain ⟨a,R,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hc : col top.1 Q.length = a := by rw [he];exact Blocks.col_right _ _ 0
  have hgt : TRIO.collt (1,1,0) a := by
    rw [← hc]
    generalize Q.length = i at h0 hb h4 ⊢
    interval_cases i <;> first | contradiction | simp [TRIO.collt,top,Badge.limit,
      Badge.pair,Badge.marked,March.top,Fan.summit,col]
  exact seqlex_irrefl _ (TRIO.seqlex_trans hh (.inl hgt))

theorem top_boundary : Boundary top := by
  have ha : Atomic top.1 := by
    refine ⟨by decide,fun i hi hl => ?_⟩
    exact (show ∀ j : Fin 7, 0 < j.val → 0 < entry top.1 0 j.val by decide) ⟨i,hl⟩ hi
  have hf : Free top.1 := fun i hi =>
    (show ∀ j : Fin 7, col top.1 j ≠ (1,0,0) by decide) ⟨i,hi⟩
  exact ⟨large_of_above top_gt.le ha.1 ha hf,top_clean,top_gt.le⟩

#print axioms top_tree
#print axioms top_boundary
end Cap
end Ytosk.Inverse.Weak

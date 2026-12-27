import Inverse.WeakCap

/-! # Removing all open intervals between P and P ++ [(1,1,0),(2,1,0)] -/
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

def Gap (Q P : Mat) := TRIO.seqlex Q P ∧ TRIO.seqlex P (limit Q)

theorem Gap.suffix (h : Gap Q P) :
    ∃ R, P = Q ++ R ∧ R ≠ [] ∧ TRIO.seqlex R [(1,1,0),(2,1,0)] := by
  have hh := h.2
  rw [Low.limit,diag,List.append_assoc] at hh
  obtain ⟨R,he⟩ : ∃ R, P = Q ++ R := by
    by_contra! hn
    have hu := TRIO.seqlex_of_sle_not_prefix (.inr hh) hn []
    rw [List.append_nil] at hu
    exact seqlex_irrefl _ (TRIO.seqlex_trans h.1 hu)
  rw [he,TRIO.seqlex_append_cancel] at hh
  refine ⟨R,he,?_,hh⟩
  rintro rfl
  rw [List.append_nil] at he
  exact seqlex_irrefl _ (he ▸ h.1 : TRIO.seqlex Q Q)

theorem Gap.upper (h : Gap Q P) : TRIO.seqlex (limit P) (limit Q) := by
  obtain ⟨R,rfl,hn,hl⟩ := h.suffix
  rw [Low.limit,Low.limit,diag,diag,List.append_assoc,List.append_assoc,List.append_assoc,
    TRIO.seqlex_append_cancel]
  cases R with
  | nil => contradiction
  | cons a R =>
    rcases hl with ha | ⟨rfl,hl⟩
    · exact .inl ha
    refine .inr ⟨rfl,?_⟩
    cases R with
    | nil => exact .inl (by simp [TRIO.collt])
    | cons b R =>
      rcases hl with hb|⟨_,hh⟩
      · exact .inl hb
      cases R <;> contradiction

theorem Gap.trans (h : Gap Q P) (g : Gap P M) : Gap Q M :=
  ⟨TRIO.seqlex_trans h.1 g.1,TRIO.seqlex_trans g.2 h.upper⟩

theorem Gap.short (h : Gap Q P) : Q.length < P.length := by
  obtain ⟨R,rfl,hn,_⟩ := h.suffix
  rw [List.length_append];have := List.length_pos_iff.mpr hn;omega

theorem first (h : ¬ Clean P) : ∃ Q, Q ≠ [] ∧ Clean Q ∧ Gap Q P := by
  induction P using WellFounded.induction (measure (fun P : Mat => P.length)).wf with
  | h P ih =>
    unfold Clean at h
    push Not at h
    obtain ⟨Q,hn,hq,hl⟩ := h
    have hg : Gap Q P := ⟨hq,hl⟩
    by_cases hc : Clean Q
    · exact ⟨Q,hn,hc,hg⟩
    obtain ⟨R,hr,hc,hh⟩ := ih Q hg.short hc
    exact ⟨R,hr,hc,hh.trans hg⟩

theorem fan_clean : Clean Fan.summit.1 := by
  intro Q hQ hl hu
  obtain ⟨R,he,hn,hh⟩ := Gap.suffix ⟨hl,hu⟩
  have hb : Q.length < 4 := Gap.short ⟨hl,hu⟩
  obtain ⟨a,R,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hc : col Fan.summit.1 Q.length = a := by rw [he];exact Blocks.col_right _ _ 0
  have h0 := List.length_pos_iff.mpr hQ
  have hgt : TRIO.collt (1,1,0) a := by
    rw [← hc]
    generalize Q.length = i at h0 hb ⊢
    interval_cases i <;> simp [TRIO.collt,March.top,Fan.summit,col]
  exact (seqlex_irrefl _ (TRIO.seqlex_trans hh (.inl hgt)))


theorem Clean.regular (h : Clean P) (hs : standard P) (ha : Fixed.Large P) :
    Fixed.Regular P := by
  refine ⟨ha,fun he => ?_⟩
  have := ha.length
  have hh := (next hs h (by omega) he).1
  omega

structure Boundary (A : trio.State) : Prop where
  large : Fixed.Large A.1
  clean : Clean A.1
  above : rank Fan.summit ≤ rank A

theorem Boundary.regular (h : Boundary A) : Fixed.Regular A.1 :=
  h.clean.regular A.2 h.large

theorem Boundary.standard (h : Boundary A) : standard (limit A.1) :=
  standard_limit A.2 h.large h.clean

def Boundary.cap (h : Boundary A) : trio.State := ⟨_,h.standard⟩

theorem Boundary.lt (h : Boundary A) : rank A < rank h.cap := by
  apply Peel.lex.mpr
  change TRIO.seqlex A.1 (limit A.1)
  rw [Low.limit,diag,List.append_assoc];exact TRIO.seqlex_prefix (by decide) _

theorem Boundary.separate (h : Boundary A) (g : Boundary B) (hl : rank A < rank B) :
    rank h.cap ≤ rank B :=
  Criterion.lex_le (g.clean _ h.large.atomic.1 (Peel.lex.mp hl))

theorem large_of_above (hh : rank Fan.summit ≤ rank B) (hn : B.1 ≠ []) (ha : Atomic B.1)
    (hf : Free B.1) : Fixed.Large B.1 := by
  refine ⟨ha,hf,?_⟩
  by_contra! hc
  have hp := List.length_pos_iff.mpr hn
  obtain ⟨c,he⟩ := List.length_eq_one_iff.mp (show B.1.length = 1 by omega)
  have h0 := Principal.head B
  rw [he] at h0
  change c = (0,0,0) at h0
  apply hh.not_gt
  rw [Peel.lex,he,h0]
  exact .inr ⟨rfl,TRIO.seqlex_nil_iff.mpr (by decide)⟩

theorem cover (ha : Fixed.Large A.1) (hh : rank Fan.summit ≤ rank A) (hn : ¬ Clean A.1) :
    ∃ B : trio.State, ∃ h : Boundary B, rank B < rank A ∧ rank A < rank h.cap := by
  obtain ⟨Q,hq,hc,hg⟩ := first hn
  obtain ⟨R,he,_,_⟩ := hg.suffix
  have hs := Sibling.take (i := Q.length) A.2
  rw [he,List.take_left] at hs
  let B : trio.State := ⟨Q,hs⟩
  have hb : rank B < rank A := Peel.lex.mpr hg.1
  have hu : rank Fan.summit ≤ rank B := by
    by_contra! hl
    apply fan_clean _ hq (Peel.lex.mp hl)
    rcases hh.eq_or_lt with he|hl
    · rw [Common.injective he];exact hg.2
    exact TRIO.seqlex_trans (Peel.lex.mp hl) hg.2
  rw [he] at ha
  have hat : Atomic Q := by
    refine ⟨hq,?_⟩
    intro i hi hi'
    have he := ha.atomic.2 i hi (by rw [List.length_append];omega)
    rw [← entry_take _ _ hi',List.take_left] at he
    exact he
  have hf : Free Q := by
    intro i hi
    have he := ha.free i (by rw [List.length_append];omega)
    rw [← col_take _ hi,List.take_left] at he
    exact he
  have h : Boundary B := ⟨large_of_above hu hq hat hf,hc,hu⟩
  exact ⟨B,h,hb,Peel.lex.mpr hg.2⟩

theorem fan_boundary : Boundary Fan.summit := ⟨fan_regular.toLarge,fan_clean,le_rfl⟩

#print axioms cover
#print axioms Boundary.separate
end Cap
end Ytosk.Inverse.Weak

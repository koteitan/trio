import Inverse.WeakUpper

/-! # Open intervals ending in (110)(22m) -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Upper
open Copies (Prefix)
variable {R N : Mat} {m k : Nat}

theorem front (hh : rank Fan.summit ≤ rank A) : col A.1 1 = (1,1,1) := by
  apply (Interval.outside A ?_).2
  intro h
  have he : ReflTransGen trio.Rel Fan.summit A := by
      rcases hh.eq_or_lt with he|hl
      · rw [Common.injective he]
      exact (BMRank.rank_lt_iff.mp hl).to_reflTransGen
  have hv : Interval.Inside Fan.summit := by
    clear hh
    induction he with
    | refl => exact h
    | tail _ hr ih => exact ih (.inr (Interval.down h hr))
  rcases hv with hv|hv
  · exact (show Fan.summit.1 ≠ Witness.highM.1 by decide) (congrArg Subtype.val hv)
  exact (show entry Fan.summit.1 2 1 ≠ 0 by decide) ((Interval.std2_test _).mp hv).2


def Gap (m : Nat) (Q P : Mat) := TRIO.seqlex Q P ∧ TRIO.seqlex P (limit m Q)

theorem Gap.suffix (h : Gap m Q P) :
    ∃ R, P = Q ++ R ∧ R ≠ [] ∧ TRIO.seqlex R [(1,1,0),(2,2,m)] := by
  have hh := h.2
  rw [limit,diag,List.append_assoc] at hh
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

theorem Gap.upper (h : Gap m Q P) : TRIO.seqlex (limit m P) (limit m Q) := by
  obtain ⟨R,rfl,hn,hl⟩ := h.suffix
  rw [limit,limit,diag,diag,List.append_assoc,List.append_assoc,List.append_assoc,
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

theorem Gap.trans (h : Gap m Q P) (g : Gap m P M) : Gap m Q M :=
  ⟨TRIO.seqlex_trans h.1 g.1,TRIO.seqlex_trans g.2 h.upper⟩

theorem Gap.short (h : Gap m Q P) : Q.length < P.length := by
  obtain ⟨R,rfl,hn,_⟩ := h.suffix
  rw [List.length_append];have := List.length_pos_iff.mpr hn;omega

theorem first (h : ¬ Clean m P) : ∃ Q, Q ≠ [] ∧ Clean m Q ∧ Gap m Q P := by
  induction P using WellFounded.induction (measure (fun P : Mat => P.length)).wf with
  | h P ih =>
    unfold Clean at h
    push Not at h
    obtain ⟨Q,hn,hq,hl⟩ := h
    have hg : Gap m Q P := ⟨hq,hl⟩
    by_cases hc : Clean m Q
    · exact ⟨Q,hn,hc,hg⟩
    obtain ⟨R,hr,hc,hh⟩ := ih Q hg.short hc
    exact ⟨R,hr,hc,hh.trans hg⟩

theorem fan_clean : Clean m Fan.summit.1 := by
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


structure Boundary (m : Nat) (A : trio.State) : Prop where
  large : Fixed.Large A.1
  clean : Clean m A.1
  above : rank Fan.summit ≤ rank A
  mark : m ≤ 1

theorem Boundary.low (h : Boundary m A) : Cap.Boundary A :=
  ⟨h.large,h.clean.low,h.above⟩

theorem Boundary.standard (h : Boundary m A) : standard (limit m A.1) :=
  standard_limit A.2 h.large h.clean (front h.above) h.mark

def Boundary.cap (h : Boundary m A) : trio.State := ⟨_,h.standard⟩

theorem Boundary.lt (h : Boundary m A) : rank A < rank h.cap := by
  apply Peel.lex.mpr
  change TRIO.seqlex A.1 (limit m A.1)
  rw [limit,diag,List.append_assoc];exact TRIO.seqlex_prefix (by simp) _

theorem Boundary.separate (h : Boundary m A) (g : Boundary m B) (hl : rank A < rank B) :
    rank h.cap ≤ rank B :=
  Criterion.lex_le (g.clean _ h.large.atomic.1 (Peel.lex.mp hl))

theorem cover (hm : m ≤ 1) (ha : Fixed.Large A.1) (hh : rank Fan.summit ≤ rank A) (hn : ¬ Clean m A.1) :
    ∃ B : trio.State, ∃ h : Boundary m B, rank B < rank A ∧ rank A < rank h.cap := by
  obtain ⟨Q,hq,hc,hg⟩ := first hn
  obtain ⟨R,he,_,_⟩ := hg.suffix
  have hs := Sibling.take (i := Q.length) A.2
  rw [he,List.take_left] at hs
  let B : trio.State := ⟨Q,hs⟩
  have hb : rank B < rank A := Peel.lex.mpr hg.1
  have hu : rank Fan.summit ≤ rank B := by
    by_contra! hl
    apply fan_clean (m := m) _ hq (Peel.lex.mp hl)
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
  have h : Boundary m B := ⟨Cap.large_of_above hu hq hat hf,hc,hu,hm⟩
  exact ⟨B,h,hb,Peel.lex.mpr hg.2⟩

theorem Boundary.next (h : Boundary m A) : Boundary m h.cap := by
  have hc : Clean m (limit m A.1) := by
    intro Q hn hl hu
    rcases TRIO.seqlex_total Q A.1 with rfl|hq|hq
    · exact seqlex_irrefl _ hu
    · exact h.clean Q hn hq (TRIO.seqlex_trans (Peel.lex.mp h.lt) hu)
    exact seqlex_irrefl _ (TRIO.seqlex_trans hu (Gap.upper ⟨hq,hl⟩))
  have hh := h.above.trans h.lt.le
  have ha : Atomic h.cap.1 := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · exact Woods.limit_atomic h.large.atomic
    have := h.mark
    obtain rfl : m = 1 := by omega
    exact Ridge.limit_atomic h.large.atomic
  refine ⟨Cap.large_of_above hh ha.1 ha ?_,hc,hh,h.mark⟩
  change Free (limit m A.1)
  intro i hi
  have hh' : (limit m A.1).length = A.1.length+2 := by simp [limit,diag]
  rw [hh'] at hi
  rcases lt_trichotomy i A.1.length with hl|rfl|hl
  · rw [← col_take _ hl,limit,diag,List.append_assoc,List.take_left]
    exact h.large.free _ hl
  · rw [limit,diag,List.append_assoc,List.singleton_append,show col (A.1 ++ [(1,1,0),(2,2,m)]) A.1.length =
      (1,1,0) from Blocks.col_right A.1 [(1,1,0),(2,2,m)] 0];decide
  rw [show i = A.1.length+1 by omega,← diag_len,limit,
    show col (diag A.1 ++ [(2,2,m)]) (diag A.1).length = (2,2,m) from
      Blocks.col_right (diag A.1) [(2,2,m)] 0]
  simp

def Pending (m : Nat) (A : trio.State) := Boundary m A ∧ rank Fan.summit < rank A ∧
  ∀ B : trio.State, ∀ g : Boundary m B, rank B < rank A → rank g.cap < rank A

theorem pending_iff : Pending m A ↔ Boundary m A ∧ rank Fan.summit < rank A ∧
    ¬ ∃ B : trio.State, ∃ g : Boundary m B, A = g.cap := by
  constructor
  · rintro ⟨h,hu,hl⟩
    refine ⟨h,hu,?_⟩
    rintro ⟨B,g,rfl⟩
    exact lt_irrefl _ (hl B g g.lt)
  rintro ⟨h,hu,hn⟩
  exact ⟨h,hu,fun B g hl => (g.separate h hl).lt_of_ne
    (fun he => hn ⟨B,g,Common.injective he.symm⟩)⟩


theorem Boundary.pending (h : Boundary m A) (hh : rank Fan.summit < rank A) :
    Cap.Pending A := by
  refine ⟨h.low,hh,fun B g hl => (g.separate h.low hl).lt_of_ne ?_⟩
  intro e
  apply h.clean B.1 g.large.atomic.1 (Peel.lex.mp hl)
  rw [← Common.injective e]
  change TRIO.seqlex (Low.limit B.1) (limit m B.1)
  rw [Low.limit,limit,TRIO.seqlex_append_cancel]
  exact .inl (by simp [TRIO.collt])

theorem Boundary.down (h : Boundary 1 A) : Boundary 0 A := by
  refine ⟨h.large,?_,h.above,by decide⟩
  intro Q hn hl hu
  apply h.clean Q hn hl
  apply TRIO.seqlex_trans hu
  rw [limit,limit,TRIO.seqlex_append_cancel]
  exact .inl (by simp [TRIO.collt])

theorem Boundary.down_pending (h : Boundary 1 A) (hh : rank Fan.summit < rank A) :
    Pending 0 A := by
  refine ⟨h.down,hh,fun B g hl => (g.separate h.down hl).lt_of_ne ?_⟩
  intro e
  apply h.clean B.1 g.large.atomic.1 (Peel.lex.mp hl)
  rw [← Common.injective e]
  change TRIO.seqlex (limit 0 B.1) (limit 1 B.1)
  rw [limit,limit,TRIO.seqlex_append_cancel]
  exact .inl (by simp [TRIO.collt])

#print axioms Boundary.next
#print axioms Boundary.pending
#print axioms cover
end Upper
end Ytosk.Inverse.Weak


import Inverse.WeakBadge

/-! # Arbitrary intervals starting with (110) and continuing at depth at least two -/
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

namespace Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)



def Clean (R P : Mat) :=
  ∀ Q, Q ≠ [] → TRIO.seqlex Q P → ¬ TRIO.seqlex P (Q ++ R)

def Gap (R Q P : Mat) := TRIO.seqlex Q P ∧ TRIO.seqlex P (Q ++ R)

theorem suffix (h : Gap R Q P) :
    ∃ S, P = Q ++ S ∧ S ≠ [] ∧ TRIO.seqlex S R := by
  have hh := h.2
  obtain ⟨S,he⟩ : ∃ S, P = Q ++ S := by
    by_contra! hn
    have hu := TRIO.seqlex_of_sle_not_prefix (.inr hh) hn []
    rw [List.append_nil] at hu
    exact seqlex_irrefl _ (TRIO.seqlex_trans h.1 hu)
  rw [he,TRIO.seqlex_append_cancel] at hh
  refine ⟨S,he,?_,hh⟩
  rintro rfl
  rw [List.append_nil] at he
  exact seqlex_irrefl _ (he ▸ h.1 : TRIO.seqlex Q Q)

theorem extend_right (hl : TRIO.seqlex S R) (hn : ¬ ∃ N, R = S ++ N) (M : Mat) :
    TRIO.seqlex (S ++ M) R := by
  induction S generalizing R with
  | nil => exact (hn ⟨_,rfl⟩).elim
  | cons a S ih =>
    cases R with
    | nil => contradiction
    | cons b R =>
      rcases hl with h|⟨rfl,h⟩
      · exact .inl h
      exact .inr ⟨rfl,ih h (by simpa using hn)⟩

theorem gap_upper (hr : Block R) (h : Gap R Q P) : TRIO.seqlex (P ++ R) (Q ++ R) := by
  obtain ⟨S,rfl,hn,hl⟩ := suffix h
  rw [List.append_assoc,TRIO.seqlex_append_cancel]
  by_cases he : ∃ N, R = S ++ N
  · obtain ⟨N,rfl⟩ := he
    have hh : N ≠ [] := by
      rintro rfl;rw [List.append_nil] at hl;exact seqlex_irrefl _ hl
    obtain ⟨c,N,rfl⟩ := List.exists_cons_of_ne_nil hh
    rw [TRIO.seqlex_append_cancel]
    have hd := hr.rest S.length (List.length_pos_iff.mpr hn) (by simp)
    have hc : col (S ++ c::N) S.length = c := Blocks.col_right _ (c::N) 0
    rw [e0_of_col hc] at hd
    obtain ⟨a,S,rfl⟩ := List.exists_cons_of_ne_nil hn
    have he : a = (1,1,0) := hr.head
    rw [he]
    exact .inl (by simp only [TRIO.collt];omega)
  exact extend_right hl he _

theorem large (hp : Fixed.Large P) (hr : Block R) : Fixed.Large (P ++ R) := by
  have he : Prefix P R (P ++ R) := ⟨hp,hr,by rw [← List.length_append,List.take_length]⟩
  have hl := hp.length
  refine ⟨⟨by simp [hp.atomic.1],fun i hi hi' => he.pos hi (by simpa using hi')⟩,?_,
    by rw [List.length_append];omega⟩
  intro i hi
  rcases lt_trichotomy i P.length with h|rfl|h
  · rw [he.left h];exact hp.free _ h
  · rw [he.start];decide
  intro hc
  have := he.depth h (by simpa using hi)
  rw [e0_of_col hc] at this;contradiction

theorem clean_fan (hr : Block R) : Clean R Fan.summit.1 := by
  intro Q hQ hl hu
  obtain ⟨S,he,hn,hh⟩ := suffix ⟨hl,hu⟩
  have hb : Q.length < 4 := by
    change Q.length < Fan.summit.1.length
    rw [he,List.length_append];have := List.length_pos_iff.mpr hn;omega
  obtain ⟨a,S,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hc : col Fan.summit.1 Q.length = a := by rw [he];exact Blocks.col_right _ _ 0
  have h0 := List.length_pos_iff.mpr hQ
  have hgt : TRIO.collt (1,1,0) a := by
    rw [← hc]
    generalize Q.length = i at h0 hb ⊢
    interval_cases i <;> simp [TRIO.collt,March.top,Fan.summit,col]
  have hn := List.length_pos_iff.mp hr.pos
  obtain ⟨c,R,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [show c = (1,1,0) from hr.head] at hh
  exact (seqlex_irrefl _ (TRIO.seqlex_trans hh (.inl hgt)))

theorem first (hr : Block R) (h : ¬ Clean R P) :
    ∃ Q, Q ≠ [] ∧ Clean R Q ∧ Gap R Q P := by
  induction P using WellFounded.induction (measure (fun P : Mat => P.length)).wf with
  | h P ih =>
    unfold Clean at h
    push Not at h
    obtain ⟨Q,hn,hq,hl⟩ := h
    have hg : Gap R Q P := ⟨hq,hl⟩
    by_cases hc : Clean R Q
    · exact ⟨Q,hn,hc,hg⟩
    have hlen : Q.length < P.length := by
      obtain ⟨S,he,hs,_⟩ := suffix hg
      rw [he,List.length_append];have := List.length_pos_iff.mpr hs;omega
    obtain ⟨N,ht,hc,hh⟩ := ih Q hlen hc
    exact ⟨N,ht,hc,TRIO.seqlex_trans hh.1 hq,TRIO.seqlex_trans hl (gap_upper hr hh)⟩


structure Edge (R : Mat) (A : trio.State) : Prop where
  large : Fixed.Large A.1
  clean : Clean R A.1
  above : rank Fan.summit ≤ rank A

structure Rule (R : Mat) (t : T) : Prop where
  block : Block R
  small : t ≤ Upper.threshold
  high : TRIO.seqlex [(1,1,0),(2,1,0)] R
  standard : ∀ {A}, Edge R A → Principal.standard (A.1 ++ R)
  extend : ∀ {A b}, Edge R A → Base A.1 b → Low.Large A.1 t →
    ∃ c, Base (A.1 ++ R) c ∧ Low.Large (A.1 ++ R) t

variable (f : Rule R t)

def cap (h : Edge R A) : trio.State := ⟨_,f.standard h⟩

theorem lt (h : Edge R A) : rank A < rank (cap f h) :=
  Peel.lex.mpr (TRIO.seqlex_prefix (List.length_pos_iff.mp f.block.pos) A.1)

theorem separate (h : Edge R A) (g : Edge R B) (hl : rank A < rank B) :
    rank (cap f h) ≤ rank B :=
  Criterion.lex_le (g.clean _ h.large.atomic.1 (Peel.lex.mp hl))

theorem next (h : Edge R A) : Edge R (cap f h) := by
  refine ⟨large h.large f.block,?_,h.above.trans (lt f h).le⟩
  intro Q hn hl hu
  rcases TRIO.seqlex_total Q A.1 with rfl|hq|hq
  · exact seqlex_irrefl _ hu
  · exact h.clean Q hn hq (TRIO.seqlex_trans (Peel.lex.mp (lt f h)) hu)
  exact seqlex_irrefl _ (TRIO.seqlex_trans hu (gap_upper f.block ⟨hq,hl⟩))

theorem low (h : Edge R A) (hr : TRIO.seqlex [(1,1,0),(2,1,0)] R) : Cap.Boundary A := by
  refine ⟨h.large,?_,h.above⟩
  intro Q hn hl hu
  apply h.clean Q hn hl
  apply TRIO.seqlex_trans hu
  rw [Low.limit,diag,List.append_assoc,TRIO.seqlex_append_cancel]
  exact hr


theorem cover (ha : Fixed.Large A.1) (hh : rank Fan.summit ≤ rank A) (hn : ¬ Clean R A.1) :
    ∃ B : trio.State, ∃ h : Edge R B, rank B < rank A ∧ rank A < rank (cap f h) := by
  obtain ⟨Q,hq,hc,hg⟩ := first f.block hn
  obtain ⟨S,he,_,_⟩ := suffix hg
  have hs := Sibling.take (i := Q.length) A.2
  rw [he,List.take_left] at hs
  let B : trio.State := ⟨Q,hs⟩
  have hb : rank B < rank A := Peel.lex.mpr hg.1
  have hu : rank Fan.summit ≤ rank B := by
    by_contra! hl
    apply clean_fan f.block _ hq (Peel.lex.mp hl)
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
  have h : Edge R B := ⟨Cap.large_of_above hu hq hat hf,hc,hu⟩
  exact ⟨B,h,hb,Peel.lex.mpr hg.2⟩

def Pending (A : trio.State) := Edge R A ∧ rank Fan.summit < rank A ∧
  ∀ B : trio.State, ∀ g : Edge R B, rank B < rank A → rank (cap f g) < rank A

theorem pending_iff : Pending f A ↔ Edge R A ∧ rank Fan.summit < rank A ∧
    ¬ ∃ B : trio.State, ∃ g : Edge R B, A = cap f g := by
  constructor
  · rintro ⟨h,hu,hl⟩
    refine ⟨h,hu,?_⟩
    rintro ⟨B,g,rfl⟩
    exact lt_irrefl _ (hl B g (lt f g))
  rintro ⟨h,hu,hn⟩
  exact ⟨h,hu,fun B g hl => (separate f g h hl).lt_of_ne
    (fun he => hn ⟨B,g,Common.injective he.symm⟩)⟩



theorem Pending.critical {f : Rule R t} (h : Pending f A) : Critical A :=
  ⟨(low h.1 f.high).regular,Peel.lex.mp h.2.1⟩

include f in
theorem strong (h : Edge R A) (ht : Certified A.1) : Low.Large A.1 t := by
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    rcases h.above.eq_or_lt with he|he
    · rw [← Common.injective he];exact Cap.fan_high.big _
    have prev (B : trio.State) (g : Edge R B) (hl : rank B < rank A) :
        ∃ c, Base B.1 c ∧ Low.Large B.1 t := by
      have hr := BMRank.rank_lt_iff.mp hl
      have hb := ht.path A rfl hr.to_reflTransGen
      obtain ⟨c,sc⟩ := base g.large.atomic g.large.free hb
      exact ⟨c,sc,ih B hr g hb⟩
    have extend (B : trio.State) (g : Edge R B) (hl : rank B < rank A) :
        ∃ c, Base (cap f g).1 c ∧ Low.Large (cap f g).1 t := by
      obtain ⟨c,sc,hc⟩ := prev B g hl
      exact f.extend g sc hc
    by_cases heq : ∃ B : trio.State, ∃ g : Edge R B, (cap f g) = A
    · obtain ⟨B,g,hg⟩ := heq
      obtain ⟨_,_,hs⟩ := extend B g ((lt f g).trans_eq (congrArg rank hg))
      rw [← hg];exact hs
    obtain ⟨b,s⟩ := base h.large.atomic h.large.free ht
    apply Upper.sufficient f.small h.above s
    intro α hl
    obtain ⟨B,hb,hα,hf,hu⟩ := (low h f.high).nearby hl he
    by_cases hc : Clean R B.1
    · obtain ⟨c,sc,hs⟩ := prev B ⟨hb,hc,hf⟩ hu
      exact ⟨B,c,sc,hs,hα,hu⟩
    obtain ⟨D,g,h1,h2⟩ := cover f hb hf hc
    obtain ⟨c,sc,hs⟩ := extend D g (h1.trans hu)
    exact ⟨(cap f g),c,sc,hs,hα.trans h2,(separate f g h (h1.trans hu)).lt_of_ne
      (fun e => heq ⟨D,g,Common.injective e⟩)⟩

theorem certify_cap (h : Edge R A) (ht : Certified A.1) :
    Certified (cap f h).1 := by
  obtain ⟨b,s⟩ := base h.large.atomic h.large.free ht
  obtain ⟨c,sc,_⟩ := f.extend h s (strong f h ht)
  change Tree (A.1 ++ R) (evaluate (A.1 ++ R))
  rw [sc.tree.eval];exact sc.tree

theorem all (H : ∀ A, Earlier A → Pending f A → Certified A.1) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  have hu : rank Fan.summit < rank A := Peel.lex.mpr hc.2
  by_cases hn : Clean R A.1
  · have h : Edge R A := ⟨hc.1.toLarge,hn,hu.le⟩
    by_cases he : ∃ B : trio.State, ∃ g : Edge R B, A = (cap f g)
    · obtain ⟨B,g,rfl⟩ := he
      exact certify_cap f g (ih B (BMRank.rank_lt_iff.mp (lt f g)))
    exact H A ih ((pending_iff f).mpr ⟨h,hu,he⟩)
  obtain ⟨B,g,hb,hl⟩ := cover f hc.1.toLarge hu.le hn
  have ht := certify_cap f g (ih B (BMRank.rank_lt_iff.mp hb))
  exact ht.path (cap f g) rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending f A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all f
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  apply BMRank.certified_of_rank ih hc.1.large.atomic
  · rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact he

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending f A → Remaining.At A.1 := by
  refine ⟨fun h A ih hc => Weak.bounds_iff.mp h A ih hc.critical,fun h => ?_⟩
  apply Forest.complete
  apply all f
  intro A ih hc
  have hb := h A ih hc
  apply certify ih hc.1.large.atomic _ hb
  rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact hb.1




theorem previous (h : Edge S A) (hh : rank Fan.summit < rank A)
    (hr : TRIO.seqlex R S) : Pending f A := by
  have hlt (Q : Mat) : TRIO.seqlex (Q ++ R) (Q ++ S) := by
    rw [TRIO.seqlex_append_cancel];exact hr
  have ha : Edge R A := ⟨h.large,fun Q hn hl hu =>
    h.clean Q hn hl (TRIO.seqlex_trans hu (hlt Q)),h.above⟩
  refine ⟨ha,hh,fun B g hl => (separate f g ha hl).lt_of_ne ?_⟩
  intro e
  apply h.clean B.1 g.large.atomic.1 (Peel.lex.mp hl)
  rw [← Common.injective e];exact hlt _

theorem drop (h : Clean R P) (hi : i < P.length) (hp : 0 < i) :
    ¬ TRIO.seqlex (P.drop i) R := by
  intro hl
  have hn := List.length_pos_iff.mp (by rw [List.length_take];omega : 0 < (P.take i).length)
  have ht : TRIO.seqlex (P.take i) P := by
    simpa using TRIO.seqlex_prefix
      (List.length_pos_iff.mp (by rw [List.length_drop];omega : 0 < (P.drop i).length)) (P.take i)
  apply h _ hn ht
  have he := (TRIO.seqlex_append_cancel (P.take i)).mpr hl
  rwa [List.take_append_drop] at he

#print axioms rank_iff
#print axioms bounds_iff
end Blocks
end Ytosk.Inverse.Weak

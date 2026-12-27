import Inverse.WeakUpperClean

/-! # A lower bound on the last raw summand at a limit of intervals -/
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

open Low (part)
open Googology.Notation.ExBuchholz
variable {α : Ordinal.{0}}

def threshold := Mountain.upper (app Lift.W one)

theorem lower (s : Base A.1 b) (hh : rank Fan.summit ≤ rank A) : threshold ≤ b := by
  rcases hh.eq_or_lt with he|hl
  · have hv := s.tree.eval
    rw [← Common.injective he,fan_base.tree.eval] at hv
    exact le_of_eq (psi.inj hv).2.1
  have hv := s.tree.cut.smaller (A := A) .refl (BMRank.rank_lt_iff.mp hl)
    (Tower.val s.tree) (Tower.val fan_base.tree)
  exact ((psi_lt_psi_z_iff.mp hv).resolve_left (lt_irrefl _)).2.le

theorem height (s : Base A.1 b) (hh : rank Fan.summit ≤ rank A) : Lift.W ≤ b :=
  (show Lift.W ≤ threshold by decide).trans (lower s hh)

theorem cut_small (hy : y < threshold) (x : T) : cut x y < threshold := by
  cases y with
  | z => exact hy
  | psi a b c =>
    rw [cut]
    split
    · exact z_lt_psi _ _ _
    exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp hy)

theorem replace_small (hy : y < threshold) : H one y < threshold := by
  have hb : ∀ u, u < threshold → add u (part y) < threshold := by
    intro u hu
    have hl : part y < threshold := psi_lt_psi_z_iff.mpr (.inl (by decide))
    cases u with
    | z => exact hl
    | psi a b c =>
      rw [Low.part,add_psi_psi];split
      · exact hl
      exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp hu)
  rw [H,sub]
  split
  · exact hb _ (cut_small hy _)
  rw [sub,add_z_right]
  exact cut_small hy _


def Bound (t b : T) := ∀ q ∈ summands b, part t ≤ q

theorem short_end (hf : Form x) (hh : High x) (hb : ¬ Bound t x) :
    ∃ p y, y < t ∧ Form y ∧ x = app p (part y) := by
  induction x with
  | z => exact (hb (by simp [Bound,summands])).elim
  | psi a y c _ _ ih =>
    obtain ⟨_,hy,hc,hl,_⟩ := cons_iff.mp hf
    obtain ⟨ha,hh'⟩ := Limit.high_psi.mp hh
    by_cases hn : c = z
    · subst c
      have hx : psi a y z < part t := lt_of_not_ge fun h => hb (by
        intro q hq;rw [List.mem_singleton.mp hq];exact h)
      rcases psi_lt_psi_z_iff.mp hx with hu|⟨rfl,hu⟩
      · exact (ha (lt_one_iff.mp hu)).elim
      exact ⟨z,y,hu,hy,rfl⟩
    have hb' : ¬ Bound t c := by
      intro h
      apply hb
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · cases c with
        | z => contradiction
        | psi => exact (h _ List.mem_cons_self).trans hl
      exact h _ hq
    obtain ⟨p,t,ht,hf',he⟩ := ih hc hh' hb'
    exact ⟨psi a y p,t,ht,hf',congrArg (psi a y) he⟩

theorem norm_end (p : T) (hy : y < threshold) (hl : threshold ≤ spArg z z (app p (part y))) :
    ∃ v, spArg z z (app p (part y)) = app v (part y) := by
  rw [spArg_app,Low.part,spArg_cons,spArg,step] at hl ⊢
  split
  · rename_i h
    rw [if_pos h] at hl
    exact (hl.not_gt (replace_small hy)).elim
  clear hl
  generalize spArg z z p = t
  induction t with
  | z => exact ⟨z,rfl⟩
  | psi a b c _ _ ih =>
    rw [add_psi_psi]
    split
    · exact ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := ih
    exact ⟨psi a b v,congrArg (psi a b) hv⟩

theorem sufficient (ht : t ≤ threshold) (hh : rank Fan.summit ≤ rank A) (s : Base A.1 b)
    (cof : ∀ α : Ordinal.{0}, α < rank A → ∃ B : trio.State, ∃ c,
      Base B.1 c ∧ Bound t (Snoc.arg B.1) ∧ α < rank B ∧ rank B < rank A) : Bound t (Snoc.arg A.1) := by
  by_contra hn
  obtain ⟨p,y,hy,_,hp⟩ := short_end (raw_form _) s.high hn
  obtain ⟨v,hv⟩ := norm_end p (hy.trans_le ht) (by rw [← hp,s.normal];exact lower s hh)
  have he : b = app v (part y) := by rw [← s.normal,hp,hv]
  subst b
  have ho := Logarithm.cut_ot s.tree.data.2.2.ot
  have hr := (BMRank.of_tree (A := A) (by unfold Certified;rw [s.tree.eval];exact s.tree)).2
    |>.trans (congrArg BMRank.value s.tree.eval)
  have hl : BMRank.value (psi z v z) < rank A := by
    rw [hr,BMRank.value_lt ho s.tree.data.2.2.ot]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [part])⟩)
  obtain ⟨B,c,sc,hc,hb,hu⟩ := cof _ hl
  have hb' := (BMRank.of_tree (A := B) (by unfold Certified;rw [sc.tree.eval];exact sc.tree)).2
    |>.trans (congrArg BMRank.value sc.tree.eval)
  rw [hb',BMRank.value_lt ho sc.tree.data.2.2.ot] at hb
  rw [hb',hr,BMRank.value_lt sc.tree.data.2.2.ot s.tree.data.2.2.ot] at hu
  have h1 := ((psi_lt_psi_z_iff.mp hb).resolve_left (lt_irrefl _)).2
  have h2 := ((psi_lt_psi_z_iff.mp hu).resolve_left (lt_irrefl _)).2
  have hc' : Bound t c := sc.ge hc
  exact h2.not_ge (app_lt_of_lt (r := part y) h1 (fun q hq => (Low.part_lt hy).trans_le (hc' q hq))).le


structure Step (m : Nat) (t : T) : Prop where
  small : t ≤ Lift.W
  mark : m ≤ 1
  apply : ∀ {A : trio.State} {b : T} (h : Boundary m A), Base A.1 b →
    Bound t (Snoc.arg A.1) → ∃ c, Base h.cap.1 c ∧ Bound t (Snoc.arg h.cap.1)

theorem wood : Step 0 (Om two) := by
  refine ⟨by decide,by decide,?_⟩
  intro A b h s hl
  have he : Snoc.arg h.cap.1 = Woods.lastArg (Snoc.arg A.1) :=
    Wood.limit_raw s hl h.standard
  have ht : Bound (Om two) (Snoc.arg h.cap.1) := by
    rw [he]
    unfold Bound Woods.lastArg
    rw [summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part (Om two) from List.mem_singleton.mp hq]
  exact ⟨_,⟨h.next.large.atomic,Wood.limit_tree s ((show Om two ≤ Lift.W by decide).trans
    (height s h.above)) hl h.standard,fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩


theorem Boundary.strong (step : Step m t) (h : Boundary m A) (ht : Certified A.1) : Bound t (Snoc.arg A.1) := by
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    rcases h.above.eq_or_lt with he|he
    · rw [← Common.injective he];exact Cap.fan_high.big _
    have prev (B : trio.State) (g : Boundary m B) (hl : rank B < rank A) :
        ∃ c, Base B.1 c ∧ Bound t (Snoc.arg B.1) := by
      have hr := BMRank.rank_lt_iff.mp hl
      have hb := ht.path A rfl hr.to_reflTransGen
      obtain ⟨c,sc⟩ := base g.large.atomic g.large.free hb
      exact ⟨c,sc,ih B hr g hb⟩
    have extend (B : trio.State) (g : Boundary m B) (hl : rank B < rank A) :
        ∃ c, Base g.cap.1 c ∧ Bound t (Snoc.arg g.cap.1) := by
      obtain ⟨c,sc,hc⟩ := prev B g hl
      exact step.apply g sc hc
    by_cases heq : ∃ B : trio.State, ∃ g : Boundary m B, g.cap = A
    · obtain ⟨B,g,hg⟩ := heq
      obtain ⟨_,_,hs⟩ := extend B g (g.lt.trans_eq (congrArg rank hg))
      rw [← hg];exact hs
    obtain ⟨b,s⟩ := base h.large.atomic h.large.free ht
    apply sufficient (step.small.trans (show Lift.W ≤ threshold by decide)) h.above s
    intro α hl
    obtain ⟨B,hb,hα,hf,hu⟩ := h.low.nearby hl he
    by_cases hc : Clean m B.1
    · obtain ⟨c,sc,hs⟩ := prev B ⟨hb,hc,hf,h.mark⟩ hu
      exact ⟨B,c,sc,hs,hα,hu⟩
    obtain ⟨D,g,h1,h2⟩ := cover h.mark hb hf hc
    obtain ⟨c,sc,hs⟩ := extend D g (h1.trans hu)
    exact ⟨g.cap,c,sc,hs,hα.trans h2,(g.separate h (h1.trans hu)).lt_of_ne
      (fun e => heq ⟨D,g,Common.injective e⟩)⟩

theorem Boundary.extend (step : Step m t) (h : Boundary m A) (ht : Certified A.1) :
    Certified h.cap.1 := by
  obtain ⟨b,s⟩ := base h.large.atomic h.large.free ht
  obtain ⟨c,sc,_⟩ := step.apply h s (h.strong step ht)
  unfold Certified;rw [sc.tree.eval];exact sc.tree

theorem all (step : Step m t) (H : ∀ A, Earlier A → Pending m A → Certified A.1) :
    ∀ A : trio.State, Certified A.1 := by
  apply all_of_critical
  intro A ih hc
  have hu : rank Fan.summit < rank A := Peel.lex.mpr hc.2
  by_cases hn : Clean m A.1
  · have h : Boundary m A := ⟨hc.1.toLarge,hn,hu.le,step.mark⟩
    by_cases he : ∃ B : trio.State, ∃ g : Boundary m B, A = g.cap
    · obtain ⟨B,g,rfl⟩ := he
      exact g.extend step (ih B (BMRank.rank_lt_iff.mp g.lt))
    exact H A ih (pending_iff.mpr ⟨h,hu,he⟩)
  obtain ⟨B,g,hb,hl⟩ := cover step.mark hc.1.toLarge hu.le hn
  have ht := g.extend step (ih B (BMRank.rank_lt_iff.mp hb))
  exact ht.path g.cap rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen

theorem rank_iff (step : Step m t) : Complete ↔ ∀ A, Earlier A → Pending m A → Correct A := by
  refine ⟨fun h A _ _ => BMRank.complete_iff.mp h A,fun h => ?_⟩
  apply Forest.complete
  apply all step
  intro A ih hc
  obtain ⟨ho,he⟩ := h A ih hc
  apply BMRank.certified_of_rank ih hc.1.large.atomic
  · rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2];exact ho
  rw [← BMRank.principal,← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact he

theorem bounds_iff (step : Step m t) : Complete ↔ ∀ A, Earlier A → Pending m A → Remaining.At A.1 := by
  refine ⟨fun h A ih hc => Weak.bounds_iff.mp h A ih (hc.1.pending hc.2.1).critical,fun h => ?_⟩
  apply Forest.complete
  apply all step
  intro A ih hc
  have hb := h A ih hc
  apply certify ih hc.1.large.atomic _ hb
  rw [← atomic_root hc.1.large.atomic A.2.1 A.2.2]
  exact hb.1


theorem wood_rank_iff : Complete ↔ ∀ A, Earlier A → Pending 0 A → Correct A :=
  rank_iff wood

theorem wood_bounds_iff : Complete ↔ ∀ A, Earlier A → Pending 0 A → Remaining.At A.1 :=
  bounds_iff wood

theorem Pending.nearby (h : Pending m A) (hl : α < rank A) :
    ∃ B : trio.State, ∃ g : Boundary m B, α < rank g.cap ∧ rank g.cap < rank A := by
  obtain ⟨B,hb,hα,hf,hu⟩ := h.1.low.nearby hl h.2.1
  by_cases hc : Clean m B.1
  · let g : Boundary m B := ⟨hb,hc,hf,h.1.mark⟩
    exact ⟨B,g,hα.trans g.lt,h.2.2 B g hu⟩
  obtain ⟨D,g,hd,hg⟩ := cover h.1.mark hb hf hc
  exact ⟨D,g,hα.trans hg,h.2.2 D g (hd.trans hu)⟩

theorem Pending.accumulation (h : Pending m A) :
    Cap.Accumulation (rank A) ∧ ∀ β < rank A, ∃ γ, β < γ ∧ γ < rank A ∧ Cap.Accumulation γ := by
  refine ⟨(Cap.pending_rank.mp (h.1.pending h.2.1)).2,fun β hl => ?_⟩
  obtain ⟨B,g,hb,hu⟩ := h.nearby hl
  exact ⟨_,hb,hu,(Cap.pending_rank.mp (g.next.pending (g.above.trans_lt g.lt))).2⟩

#print axioms sufficient
#print axioms Boundary.strong
#print axioms Boundary.extend
#print axioms wood_rank_iff
#print axioms wood_bounds_iff
#print axioms Pending.accumulation
end Upper
end Ytosk.Inverse.Weak

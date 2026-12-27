import Inverse.WeakClean

/-! # Every certified boundary admits a new (110)(210) interval -/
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

def Bound (b : T) := ∀ q ∈ summands b, part (Om one) ≤ q

theorem short_end (hf : Form x) (hh : High x) (hb : ¬ Bound x) :
    ∃ p y, y < Om one ∧ Form y ∧ x = app p (part y) := by
  induction x with
  | z => exact (hb (by simp [Bound,summands])).elim
  | psi a y c _ _ ih =>
    obtain ⟨_,hy,hc,hl,_⟩ := cons_iff.mp hf
    obtain ⟨ha,hh'⟩ := Limit.high_psi.mp hh
    by_cases hn : c = z
    · subst c
      have hx : psi a y z < part (Om one) := lt_of_not_ge fun h => hb (by
        intro q hq;rw [List.mem_singleton.mp hq];exact h)
      rcases psi_lt_psi_z_iff.mp hx with hu|⟨rfl,hu⟩
      · exact (ha (lt_one_iff.mp hu)).elim
      exact ⟨z,y,hu,hy,rfl⟩
    have hb' : ¬ Bound c := by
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

theorem norm_end (p : T) (hy : y < Om one) (hf : Form y) :
    ∃ v, spArg z z (app p (part y)) = app v (part y) := by
  rw [spArg_app,Low.part,spArg_cons,spArg,step]
  split
  · rename_i h
    have hh : head y < Om (add one one) := (head_le_self _).trans_lt
      (hy.trans (by decide))
    have he : z < y := (z_le _).trans_lt h.1
    refine ⟨z,?_⟩
    rw [H,cut_allLt (hf.low hh),sub,if_pos (show lt (psi one z z) (psi one y z) = true from
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,he⟩) : psi one z z < psi one y z))]
    rfl
  generalize spArg z z p = t
  induction t with
  | z => exact ⟨z,rfl⟩
  | psi a b c _ _ ih =>
    rw [add_psi_psi]
    split
    · exact ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := ih
    exact ⟨psi a b v,congrArg (psi a b) hv⟩

open Googology.Notation.ExBuchholz
open Epsilon (Points number number_rank)
variable {α : Ordinal.{0}}

theorem Boundary.nearby (h : Boundary A) (hl : α < rank A) (hh : rank Fan.summit < rank A) :
    ∃ B : trio.State, Fixed.Large B.1 ∧ α < rank B ∧ rank Fan.summit ≤ rank B ∧ rank B < rank A := by
  have hu := max_lt hl hh
  let X := point h.regular
  have he : rank A = Ord.eps (number X) := number_rank X
  haveI : Small.{0} {a : Ordinal.{0} // a < number X} := Ordinal.small_Iio _
  rw [he,Ord.eps_limit (number_limit h.regular),Ordinal.lt_iSup_iff] at hu
  obtain ⟨β,hβ⟩ := hu
  have hr := (Ord.eps_strictMono β.2).trans_eq he.symm
  obtain ⟨B,hb,_⟩ := Common.realizes A hr.le
  refine ⟨B,(Epsilon.iff_large B).mp ?_,(le_max_left _ _).trans_lt (hβ.trans_eq hb.symm),
    (le_max_right _ _).trans (hβ.trans_eq hb.symm).le,hb.trans_lt hr⟩
  unfold Epsilon.Fixed;rw [hb,Ord.opow_eps]

theorem sufficient (s : Base A.1 b)
    (cof : ∀ α : Ordinal.{0}, α < rank A → ∃ B : trio.State, ∃ c,
      Base B.1 c ∧ Strong B.1 ∧ α < rank B ∧ rank B < rank A) : Strong A.1 := by
  by_contra hn
  obtain ⟨p,y,hy,hf,hp⟩ := short_end (raw_form _) s.high hn
  obtain ⟨v,hv⟩ := norm_end p hy hf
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
  have hc' : Bound c := sc.ge hc
  exact h2.not_ge (app_lt_of_lt (r := part y) h1 (fun q hq => (Low.part_lt hy).trans_le (hc' q hq))).le

theorem Boundary.strong (h : Boundary A) (ht : Certified A.1) : Strong A.1 := by
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    rcases h.above.eq_or_lt with he|he
    · rw [← Common.injective he];exact fan_strong
    have prev (B : trio.State) (g : Boundary B) (hl : rank B < rank A) :
        ∃ c, Base B.1 c ∧ Strong B.1 := by
      have hr := BMRank.rank_lt_iff.mp hl
      have hb := ht.path A rfl hr.to_reflTransGen
      obtain ⟨c,sc⟩ := base g.large.atomic g.large.free hb
      exact ⟨c,sc,ih B hr g hb⟩
    have extend (B : trio.State) (g : Boundary B) (hl : rank B < rank A) :
        ∃ c, Base g.cap.1 c ∧ Strong g.cap.1 := by
      obtain ⟨c,sc,hc⟩ := prev B g hl
      exact ⟨_,Insert.limit_seed sc hc g.standard⟩
    by_cases heq : ∃ B : trio.State, ∃ g : Boundary B, g.cap = A
    · obtain ⟨B,g,hg⟩ := heq
      obtain ⟨_,_,hs⟩ := extend B g (g.lt.trans_eq (congrArg rank hg))
      rw [← hg];exact hs
    obtain ⟨b,s⟩ := base h.large.atomic h.large.free ht
    apply sufficient s
    intro α hl
    obtain ⟨B,hb,hα,hf,hu⟩ := h.nearby hl he
    by_cases hc : Clean B.1
    · obtain ⟨c,sc,hs⟩ := prev B ⟨hb,hc,hf⟩ hu
      exact ⟨B,c,sc,hs,hα,hu⟩
    obtain ⟨D,g,h1,h2⟩ := cover hb hf hc
    obtain ⟨c,sc,hs⟩ := extend D g (h1.trans hu)
    exact ⟨g.cap,c,sc,hs,hα.trans h2,(g.separate h (h1.trans hu)).lt_of_ne
      (fun e => heq ⟨D,g,Common.injective e⟩)⟩

theorem Boundary.extend (h : Boundary A) (ht : Certified A.1) : Certified h.cap.1 :=
  (strong_limit h.large.atomic h.large.free ht (h.strong ht) h.standard).1

#print axioms Boundary.strong
#print axioms Boundary.extend
end Cap
end Ytosk.Inverse.Weak

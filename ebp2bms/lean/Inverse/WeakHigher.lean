import Inverse.WeakFifth

/-! # Extending the block argument past its old bound on the last summand -/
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

namespace Higher
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


open Blocks (Edge Clean Rule)
open Upper (Bound)
open Googology.Notation.ExBuchholz

def ceiling := app threshold (Om two)

theorem cut_le (hy : y < ceiling) (hf : Form y) : cut (add one one) y ≤ threshold := by
  rcases lt_or_ge y threshold with h|h
  · exact (Upper.cut_small h _).le
  cases y with
  | z => exact z_le _
  | psi a b c =>
    change psi a b c < psi wT (app Lift.W one) (Om two) at hy
    rcases psi_lt_psi.mp hy with ha|⟨ha,hb⟩|⟨ha,hb,hc⟩
    · exact (h.not_gt (psi_lt_psi_z_iff.mpr (.inl ha))).elim
    · exact (h.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨ha,hb⟩))).elim
    subst a b
    have he := cut_allLt ((cons_iff.mp hf).2.2.1.low ((head_le_self c).trans_lt hc))
    change cut two _ ≤ threshold
    rw [cut,he,if_neg (by decide)]
    exact le_rfl

theorem last_sum (u y : T) : ∃ v, add u (part y) = app v (part y) := by
  induction u with
  | z => exact ⟨z,rfl⟩
  | psi a b c _ _ ih =>
    rw [Low.part,add_psi_psi]
    split
    · exact ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := ih
    exact ⟨psi a b v,congrArg (psi a b) hv⟩

theorem norm_end (p : T) (hy : y < ceiling) (hf : Form y)
    (hl : threshold < spArg z z (app p (part y))) :
    ∃ v, spArg z z (app p (part y)) = app v (part y) := by
  rw [spArg_app,Low.part,spArg_cons,spArg,step] at hl ⊢
  split
  · rename_i h
    rw [if_pos h,H,sub] at hl
    rw [H,sub]
    split
    · exact last_sum _ _
    rename_i hn
    rw [if_neg hn,sub,add_z_right] at hl
    exact ((cut_le hy hf).not_gt hl).elim
  exact last_sum _ _

theorem above (s : Base A.1 b) (hl : rank Fan.summit < rank A) : threshold < b := by
  have hv := s.tree.cut.smaller (A := A) .refl (BMRank.rank_lt_iff.mp hl)
    (Tower.val s.tree) (Tower.val fan_base.tree)
  exact ((psi_lt_psi_z_iff.mp hv).resolve_left (lt_irrefl _)).2

theorem sufficient (ht : t ≤ ceiling) (hh : rank Fan.summit < rank A) (s : Base A.1 b)
    (cof : ∀ α : Ordinal.{0}, α < rank A → ∃ B : trio.State, ∃ c,
      Base B.1 c ∧ Bound t (Snoc.arg B.1) ∧ α < rank B ∧ rank B < rank A) : Bound t (Snoc.arg A.1) := by
  by_contra hn
  obtain ⟨p,y,hy,hyf,hp⟩ := Upper.short_end (raw_form _) s.high hn
  obtain ⟨v,hv⟩ := norm_end p (hy.trans_le ht) hyf (by rw [← hp,s.normal];exact above s hh)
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



structure Step (R : Mat) (t : T) : Prop where
  block : Block R
  small : t ≤ ceiling
  positive : threshold ≤ t
  high : TRIO.seqlex [(1,1,0),(2,1,0)] R
  standard : ∀ {A}, Edge R A → Principal.standard (A.1 ++ R)
  extend : ∀ {A b}, Edge R A → Base A.1 b → Low.Large A.1 t →
    ∃ c, Base (A.1 ++ R) c ∧ Low.Large (A.1 ++ R) t

variable (f : Step R t)
open Blocks (low)
def cap (h : Edge R A) : trio.State := ⟨_,f.standard h⟩

theorem lt (h : Edge R A) : rank A < rank (cap f h) :=
  Peel.lex.mpr (TRIO.seqlex_prefix (List.length_pos_iff.mp f.block.pos) A.1)

theorem separate (h : Edge R A) (g : Edge R B) (hl : rank A < rank B) :
    rank (cap f h) ≤ rank B :=
  Criterion.lex_le (g.clean _ h.large.atomic.1 (Peel.lex.mp hl))

theorem cover (ha : Fixed.Large A.1) (hh : rank Fan.summit ≤ rank A) (hn : ¬ Clean R A.1) :
    ∃ B : trio.State, ∃ h : Edge R B, rank B < rank A ∧ rank A < rank (cap f h) := by
  obtain ⟨Q,hq,hc,hg⟩ := Blocks.first f.block hn
  obtain ⟨S,he,_,_⟩ := Blocks.suffix hg
  have hs := Sibling.take (i := Q.length) A.2
  rw [he,List.take_left] at hs
  let B : trio.State := ⟨Q,hs⟩
  have hb : rank B < rank A := Peel.lex.mpr hg.1
  have hu : rank Fan.summit ≤ rank B := by
    by_contra! hl
    apply Blocks.clean_fan f.block _ hq (Peel.lex.mp hl)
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
    apply sufficient f.small he s
    intro α hl
    obtain ⟨B,hb,hα,hf,hu⟩ := (low h f.high).nearby hl he
    by_cases hc : Clean R B.1
    · obtain ⟨c,sc,hs⟩ := prev B ⟨hb,hc,hf⟩ hu
      exact ⟨B,c,sc,hs,hα,hu⟩
    obtain ⟨D,g,h1,h2⟩ := cover f hb hf hc
    obtain ⟨c,sc,hs⟩ := extend D g (h1.trans hu)
    exact ⟨(cap f g),c,sc,hs,hα.trans h2,(separate f g h (h1.trans hu)).lt_of_ne
      (fun e => heq ⟨D,g,Common.injective e⟩)⟩


include f in
theorem rule : Rule R threshold := by
  refine ⟨f.block,le_rfl,f.high,f.standard,?_⟩
  intro A b h s _
  have ho : Certified A.1 := by unfold Certified;rw [s.tree.eval];exact s.tree
  obtain ⟨c,hc,hl⟩ := f.extend h s (strong f h ho)
  exact ⟨c,hc,hl.mono f.positive⟩

#print axioms strong
#print axioms rule
end Higher

namespace Quad.End
open Low (part)
open Upper (threshold)
open Blocks (Rule Pending)

theorem step : Higher.Step band bound := by
  refine ⟨shape,by decide,by decide,Search.lex_iff.mp (by decide),?_,?_⟩
  · intro A h
    rw [← form]
    exact standard_band h
  intro A b h s hl
  have hs := standard_band h
  have ht : Low.Large (put A.1) bound := by
    unfold Low.Large
    rw [raw s hl hs,arg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part bound from List.mem_singleton.mp hq]
  rw [← form]
  exact ⟨arg b,⟨by rw [form];exact (Blocks.large h.large shape).atomic,
    tree h.large s hl (Upper.lower s h.above) hs,fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩

theorem rule : Rule band threshold := Higher.rule step

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Correct A :=
  Blocks.rank_iff rule

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Remaining.At A.1 :=
  Blocks.bounds_iff rule

theorem above_roof (h : Pending rule A) : rank roof < rank A := by
  have hf : Blocks.Edge band Fan.summit := ⟨fan_regular.toLarge,Blocks.clean_fan shape,le_rfl⟩
  have he : Blocks.cap rule hf = roof := Subtype.ext (form _).symm
  rw [← he];exact h.2.2 _ hf h.2.1

#print axioms rule
#print axioms rank_iff
#print axioms bounds_iff
#print axioms above_roof
end Quad.End
end Ytosk.Inverse.Weak

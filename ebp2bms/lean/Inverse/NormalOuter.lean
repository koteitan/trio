import Inverse.NormalZero

/-! # A matrix representation with a normalized argument at each internal node -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem Body.word (h : Body a d M y) : ∃ t, Word d M t := by
  obtain ⟨_,_,_,_,_,rfl,_,hr,ht,_⟩ := h
  obtain ⟨_,hf⟩ := hr.positive
  exact ⟨_,hf.join (.ground ht)⟩

inductive Outer : Mat → T → Prop
  | nil : Outer [] z
  | snoc {L R : Mat} {x y : T} {r : Nat} :
      Outer L x → Body (idx r) 2 R y → isOT (node r y) = true →
      Outer (L ++ block r 1 R) (app x (node r y))

theorem Outer.attach (h : Outer L x) (g : Piece r 1 M y) :
    Outer (L ++ M) (app x (node r y)) := by
  obtain ⟨_,_,rfl,hr,ho⟩ := g
  exact h.snoc hr.body ho

theorem Outer.full (h : Outer L x) : ∃ t, Full 1 L t := by
  induction h with
  | nil => exact ⟨_,.nil⟩
  | @snoc L R x y r _ g _ ih =>
    obtain ⟨_,hf⟩ := ih
    obtain ⟨_,hw⟩ := g.word
    exact ⟨_,hf.snoc (r := r) hw⟩

theorem Outer.before (h : Outer L x) : Before 1 L x := by
  induction h with
  | nil => exact Before.nil
  | snoc _ g ho ih =>
    intro R t ht hx
    rw [app_assoc] at hx
    rw [List.append_assoc,app_assoc]
    exact ih (g.before ho ht (isOT_app_right hx)) hx

def Rep (P : Mat) (b : T) (N : Mat) (t : T) : Prop :=
  ∃ L x M y, Outer L x ∧ Tree M y ∧ N = P ++ L ++ liftBy 1 M ∧
    t = wrap (app b x) y

theorem Outer.rep (h : Outer L x) : Rep P b (P++L) (wrap b x) :=
  ⟨L,x,[],z,h,empty_tree,by simp [lift_nil],by simp [wrap]⟩

theorem Outer.last (h : Outer L x) (g : Body (idx r) 2 M y) (ho : isOT (node r y) = true) :
    Rep P b (P ++ L ++ block r 1 M) (wrap (app b x) (node r y)) := by
  rw [List.append_assoc,wrap,app_assoc]
  exact (h.snoc g ho).rep

theorem Outer.piece (h : Outer L x) (g : Piece r 1 M y) :
    Rep P b (P ++ L ++ M) (wrap (app b x) (node r y)) := by
  rw [List.append_assoc,wrap,app_assoc]; exact (h.attach g).rep

theorem Rep.data (h : Rep P b N t) (s : After.Base P b) (hs : standard N)
    (ho : isOT t = true) : Atomic N ∧ isOT (Snoc.arg N) = true ∧ Roots N t := by
  obtain ⟨L,x,M,y,hf,ht,rfl,rfl⟩ := h
  rw [List.append_assoc] at hs ⊢
  rw [wrap,app_assoc] at ho ⊢
  have hr := Before.ground hf.before ht (isOT_app_right (isOT_arg ho))
  obtain ⟨_,hw⟩ := hr.shape
  refine ⟨hw.atomic s.seed.atomic,?_⟩
  by_cases hm : L ++ liftBy 1 M = []
  · obtain ⟨hl,hm⟩ := List.append_eq_nil_iff.mp hm
    have hv := congrArg List.length hm
    rw [Groups.lift_length,List.length_nil] at hv
    have he : y = z := by rw [← ht.eval,List.length_eq_zero_iff.mp hv];rfl
    have hx : x = z := by
      cases hf with
      | nil => rfl
      | snoc => simp [block] at hl
    rw [hl,hm,List.append_nil,List.append_nil,hx,he,app_z_right,app_z_right]
    exact ⟨s.seed.argOT,s.seed.tree.data.2.2⟩
  obtain ⟨hh,hg⟩ := hr.roots s.seed s.eq hm hs ho
  exact ⟨by rw [hh]; exact isOT_arg ho,hg⟩

def Induct (P : Mat) (b : T) (D : trio.State) :=
  ∀ E : trio.State, rank E < rank D → ∀ {u : T}, Rep P b E.1 u → isOT u = true → Tree E.1 u

theorem active_tree {D : trio.State} (h : After.Base P b) (hf : Outer L x) (hg : Active r 1 M y)
    (hd : D.1 = P ++ L ++ M) (ho : isOT (wrap (app b x) (node r y)) = true)
    (ih : Induct P b D) : Tree D.1 (wrap (app b x) (node r y)) := by
  have hp : Rep P b D.1 (wrap (app b x) (node r y)) := by rw [hd];exact hf.piece hg.1
  obtain ⟨ha,_,hr⟩ := hp.data h D.2 ho
  obtain ⟨hc,hb⟩ := hg.root ho
  have hh (n : Nat) : Tree (expand D.1 (n+2)) (evaluate (expand D.1 (n+2))) := by
    obtain ⟨R,w,hw,he,ht,_⟩ := hb n
    have hh := ih (trio.step D (n+2)) (BMRank.decrease ⟨ha.1,_,rfl⟩)
      (u := wrap (app b x) (node r w)) (by
        change Rep P b (expand D.1 _) _
        rw [hd,he]; exact hf.piece hw) ht
    exact hh.eval.symm ▸ hh
  have he := bounds h hf.before hg (hd ▸ D.2) ho
  rw [← hd] at he
  have hv := hr.value D.2.1 D.2.2
  refine .node (fun n => evaluate (expand D.1 n)) D.2.1 D.2.2 hr ?_ ?_ ?_
  · intro n _
    exact (hh n).path (trio.step D (n+2)) rfl (expansion_reach D (by omega : n ≤ n+2))
  · intro n _
    obtain ⟨R,w,hw,hx,ht,_,hl⟩ := hb n
    have hn := (hh n).path (trio.step D (n+2)) rfl (expansion_reach D (by omega : n ≤ n+2))
    have hl' : evaluate (trio.step D (n+2)).1 < wrap (app b x) (node r y) := by
      have hs' : standard (expand D.1 (n+2)) := (trio.step D (n+2)).2
      change evaluate (expand D.1 (n+2)) < _
      rw [hd,hx] at hs' ⊢
      rw [value h hf.before hw hs' ht];exact hl
    change evaluate (trio.step D n).1 < _
    rcases reflTransGen_iff_eq_or_transGen.mp (expansion_reach D (by omega : n ≤ n+2)) with eq|h'
    · rw [← eq];exact hl'
    exact ((Woods.tree_lt hn (hh n)).mp (BMRank.rank_lt_iff.mpr h')).trans hl'
  intro t ht hl
  obtain ⟨i,hi⟩ := fs_cof_omega _ ho hc _ ht hl
  obtain ⟨j,_,hj,_⟩ := he.2 i
  rw [hv] at hj
  exact ⟨j,hi.le.trans hj⟩

#print axioms active_tree
end Ytosk.Inverse.Normal

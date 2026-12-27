import Inverse.Spiral

/-! # The complete local argument for lists of (211) branches -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open BMRank (rank)
variable {k : Nat} {D : trio.State} {M : Mat} {W : List Mat}

theorem placed_ready (h : Placed k (W.map label)) (hn : W ≠ [])
    (hd : D.1 = pack k W) (ih : Earlier D) : Snoc.Ready D.1 := by
  induction W using List.reverseRecOn with
  | nil => contradiction
  | append_singleton W M _ =>
    rw [List.map_append,List.map_singleton] at h
    have hh : Placed k (W.map label) := ⟨fun _ h' => h.1 _ (List.mem_append_left _ h'),
      fun _ h' => h.2 _ (List.mem_append_left _ h')⟩
    rw [pack_snoc] at hd
    by_cases hm : M = []
    · subst M; exact Layers.ready hh hd ih
    have ht : Certified M := h.1 (label M) (by simp)
    have hx : Small k (evaluate M) := ⟨ht.data.2.2.ot,h.2 (label M) (by simp)⟩
    exact snoc_ready hh ht hx hm hd ih

theorem all_ready (hd : D.1 = pack k W) (hn : W ≠ []) (hl : rank D < rank (A k))
    (ih : Earlier D) : Snoc.Ready D.1 := placed_ready (placed hd hl ih) hn hd ih

def Branches (D : trio.State) : Prop :=
  ∃ k W, D.1 = pack k W ∧ W ≠ [] ∧ TRIO.seqlex D.1 (A k).1

theorem contains (h : Covered D) : Branches D := by
  obtain ⟨k,W,M,hM,_,hl⟩ := h
  exact ⟨k,W ++ [M],hM,by simp,hl⟩

theorem contains_push (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) : Branches D := by
  refine ⟨k,[M],?_,by simp,Peel.lex.mp ?_⟩
  · rw [hd,pack,List.map_singleton,label,cons_chain]; simp [pieces]
  obtain ⟨n,_,hh⟩ := Peel.window hd hz
  exact hh.trans_lt (BMRank.decrease ⟨(Forest.base (k+1)).1,n+1,rfl⟩)

theorem complete_of_outside (h : ∀ D : trio.State, Earlier D → Limit.Core D →
    (∀ k, D ≠ A k) → ¬ Branches D → Snoc.Ready D.1) : Complete := by
  apply complete_of_rest
  intro D ih hc ha _ _
  by_cases he : Branches D
  · obtain ⟨k,W,hd,hn,hl⟩ := he
    exact all_ready hd hn (Peel.lex.mpr hl) ih
  exact h D ih hc ha he

theorem eval_pack (hd : D.1 = pack k W) (hn : W ≠ []) (h : Placed k (W.map label)) :
    evaluate D.1 = F k (omega (arg (W.map label))) := by
  have hh := h.arg_small
  exact (data hd (by simp [hn]) h.1 (hh.1.outer hh.2) D.2.1 D.2.2).2.2

theorem all_correct (hd : D.1 = pack k W) (hn : W ≠ [])
    (hl : rank D < rank (A k)) (ih : Earlier D) :
    rank D = BMRank.value (F k (omega (arg (W.map label)))) := by
  rw [← eval_pack hd hn (placed hd hl ih)]
  exact (BMRank.of_tree (all_ready hd hn hl ih).1).2

#print axioms all_correct
#print axioms complete_of_outside
end Ytosk.Inverse.Groups

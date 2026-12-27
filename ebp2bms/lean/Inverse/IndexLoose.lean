import Inverse.IndexGap

/-! # An anchor without its body, preceded by nonuniform add units -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

structure Loose (M : Mat) (j : Nat) (a s : T) : Prop extends Shape M (j*2) j where
  lt : a < s
  between : isOT a = true → isOT (F 0 s) = true → s < E0 →
    ∃ y, Gap s y ∧ ∀ {P N : Mat} {ρ : Valn}, N = P ++ M → Cons N ρ → ρ.v P.length = a →
      ρ.o P.length = psi a (psi s y z) z

theorem base_loose (hd : Placed 0 L) (j : Nat) (a : T) :
    Loose (block j L ++ [((j+1)*2,j+1,0)]) j a (add a (unit L)) := by
  have hh : Shape (block j L) (j*2) j := (alone hd j a).toShape
  have hl := hh.len
  refine ⟨⟨by simp;omega,?_,?_,?_⟩,unit_gt hd a,?_⟩
  · rw [← col_take _ (by omega : 0 < (block j L).length),List.take_left,hh.root]
  · rw [← col_take _ hl,List.take_left];exact hh.next
  · intro t ht hi
    by_cases he : t < (block j L).length
    · rw [← entry_take _ _ he,List.take_left];exact hh.rest _ ht he
    rw [show t = (block j L).length+0 by simp at hi;omega,Blocks.ent_right]
    change j*2+1 < (j+1)*2;omega
  intro ha hs hlow
  have hu : one < unit L := (hd.arg_small.1.outer hd.arg_small.2).pos
  have hg := gap hs hlow (isOT_add ha (show isOT one = true from rfl))
    ((z_le a).trans_lt (lt_add_principal _ _ _)) (add_lt_add_left a hu)
  refine ⟨_,hg,?_⟩
  intro P N ρ he hc hv
  rw [← List.append_assoc] at he
  have h := layer he (.inr (.inr rfl)) hd.1 hc
  exact terminal h hc hv ha hd (by rw [he,List.length_append,List.length_append,block_len];rfl) rfl hg

theorem Loose.cons (h : Loose N (j+1) (add a (unit L)) s) (hd : Placed 0 L) :
    Loose (block j L ++ N) j a s := by
  refine ⟨shape_block (.inr h.toShape),lt_trans (unit_gt hd a) h.lt,?_⟩
  intro ha hs hlow
  obtain ⟨y,hg,ho⟩ := h.between (isOT_add ha (single hd).1) hs hlow
  refine ⟨y,hg,?_⟩
  intro P M ρ he hc hv
  rw [← List.append_assoc] at he
  have hh := layer he (.inr (.inl h.toShape)) hd.1 hc
  have hl : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hi : P.length + Layers.size 0 L+1 < M.length := by
    rw [he,List.length_append,hl];exact Nat.add_lt_add_left h.len _
  have ht := edge_value hh hc hv ha hd hi (by rw [← hl,he,Blocks.col_right,Nat.add_comm 1];exact h.next)
  have hv' := ho he hc (by rw [hl,ht])
  rw [hl] at hv'
  exact hg.prepend hh hc hv ha hd (by omega) h.lt (unit_gt hd a).le hv'

theorem Loose.roots (h : Loose M 0 z s) (hs : Std M) (ho : isOT (F 0 s) = true) (hl : s < E0) :
    ∃ y, Gap s y ∧ Stack.Roots M (psi z (psi s y z) z) := by
  obtain ⟨y,hg,he⟩ := h.between rfl ho hl
  refine ⟨y,hg,?_⟩
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt h.len),fun _ hi hi' => h.later hi hi'⟩
  apply Stack.Roots.atom ⟨hg.ot,_,_,rfl⟩
  intro P ρ r hc _
  have hv : ρ.v P.length = z := by
    have he : col (P++M) P.length = (0,0,0) := (Blocks.col_right P M 0).trans h.root
    rw [(hc _ (by simp;have := h.len;omega : P.length < (P++M).length)).2,vRhs,if_pos (e1_of_col he)]
  rw [ha.roots_eq hs,List.map_singleton,Nat.add_zero,he (P := P) rfl hc hv]

#print axioms Loose.cons
end Ytosk.Inverse.Index

import Inverse.VaultReturnGrandRow

/-! # First disagreement in a row with two changing tails

All old positions compare weakly. At the first strict one, the
decreasing right row makes every later term smaller as well.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace RowCut
variable {A B : List Nat} {L R P : List T} {f g : Nat → T}

theorem mismatch (h : ∀ i ∈ A, g i ≤ f i) (ne : ¬ ∀ i ∈ A, g i = f i) :
    ∃ P l r x y, A.map f = P ++ x::l ∧ A.map g = P ++ y::r ∧ y < x := by
  induction A with
  | nil => simp at ne
  | cons a A ih =>
    rcases lt_or_eq_of_le (h a List.mem_cons_self) with lt|eq
    · exact ⟨[],_,_,_,_,rfl,rfl,lt⟩
    obtain ⟨P,l,r,x,y,hl,hr,lt⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (by
      intro he
      apply ne
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact eq
      exact he i hi)
    exact ⟨f a::P,l,r,x,y,by rw [List.map_cons,hl];rfl,by rw [List.map_cons,hr,eq];rfl,lt⟩

theorem agree (hL : ∀ x ∈ A.map f ++ L, Single x) (hR : Row (A.map g ++ R))
    (le : ∀ i ∈ A, g i ≤ f i) (rev : sumN (A.map f ++ L) ≤ sumN (A.map g ++ R)) :
    ∀ i ∈ A, g i = f i := by
  by_contra ne
  obtain ⟨P,l,r,x,y,hl,hr,lt⟩ := mismatch le ne
  rw [hl,List.append_assoc,List.cons_append] at hL rev
  rw [hr,List.append_assoc,List.cons_append] at hR rev
  apply rev.not_gt
  apply sum_strict _ hL hR.1
  refine ⟨P,x,l ++ L,y::(r ++ R),rfl,rfl,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact lt
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp hR.2).2.1).1 u hu).trans_lt lt

theorem extend (hL : ∀ x ∈ A.map f ++ L, Single x) (hR : Row (A.map g))
    (le : ∀ i ∈ A, g i ≤ f i) :
    sumN (A.map g) ≤ sumN (A.map f ++ L) := by
  by_contra! rev
  have he := agree hL (R:=[]) (by simpa using hR) le (by simpa using rev.le)
  rw [List.map_congr_left he] at rev
  exact rev.not_ge (le_sumN_appendO _ _
    (fun _ hx => (hL _ (List.mem_append_left _ hx)).1)
    (fun _ hx => (hL _ (List.mem_append_right _ hx)).1))

theorem extra {x : T} (hL : ∀ u ∈ A.map f ++ x::L, Single u) (hR : Row (A.map g ++ R))
    (le : ∀ i ∈ A, g i ≤ f i) (lt : ∀ u ∈ R, u < x) :
    sumN (A.map g ++ R) < sumN (A.map f ++ x::L) := by
  by_contra! rev
  have he := agree hL hR le rev
  rw [List.map_congr_left he] at rev hR
  exact rev.not_gt (sum_strict ⟨A.map f,x,L,R,rfl,rfl,lt⟩ hL hR.1)

theorem kids (M : Mat) (x a : Nat) : ∃ L, children M x = children (M.take a) x ++ L ∧
    ∀ k ∈ L, a ≤ k := by
  refine ⟨_,by rw [children_take];exact AT0.filter_lt_split _ _ (children_sorted M x),?_⟩
  intro k hk
  simpa using (List.mem_filter.mp hk).2

theorem split_kids (g : Chain M d j t) (hs : s < t) :
    ∃ L R, children M (d+s) = children (M.take (d+t)) (d+s) ++ L ∧
      children M (j+s) = (children (M.take (d+t)) (d+s)).map (shk d (j-d)) ++ R ∧
      (∀ k ∈ L, d+t ≤ k) ∧ (∀ k ∈ R, j+t ≤ k) := by
  obtain ⟨L,hl,bl⟩ := kids M (d+s) (d+t)
  obtain ⟨R,hr,br⟩ := kids M (j+s) (j+t)
  have := g.before
  have e := g.kids (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at e
  rw [e] at hr
  exact ⟨L,R,hl,hr,bl,br⟩

#print axioms agree
#print axioms extra
end RowCut
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

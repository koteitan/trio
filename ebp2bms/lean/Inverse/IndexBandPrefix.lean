import Inverse.IndexTwin

/-! # Cutting the last marker at any of its internal columns -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {r : Nat} {x y : T}

theorem short_tree (h : Stack.Tree M x) (hl : x < top 0) (hi : i < M.length) :
    Stack.Tree (M.take i) (evaluate (M.take i)) ∧ evaluate (M.take i) < x := by
  let E := h.cut.last
  let D : trio.State := ⟨M.take i,Sibling.take E.2⟩
  have he : h.cut.Inside D := by
    rw [Locate.inside_rank]
    exact Mountain.prefix_le (L := M.drop i) (List.take_append_drop i M).symm
  exact ⟨h.path E rfl he,((Locate.tree_line h hl).inc hi).trans_eq h.eval⟩

theorem arg_part (hd : Placed 0 L) (hi : i < (band d r L).length) :
    ∃ K, (band d r L).take i = band d r K ∧ Placed 0 K ∧ arg K < arg L := by
  induction L using List.reverseRecOn with
  | nil => simp [band] at hi
  | append_singleton L q ih =>
    obtain ⟨M,x⟩ := q
    have ht : Stack.Tree M x := hd.1 _ (List.mem_append_right _ List.mem_cons_self)
    have hx : Small 0 x := ⟨ht.data.2.2.ot,hd.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
    have hp : Placed 0 L := ⟨fun p h => hd.1 _ (List.mem_append_left _ h),
      fun p h => hd.2 _ (List.mem_append_left _ h)⟩
    have snoc (A : Mat) (u : T) : band d r (L ++ [(A,u)]) =
        band d r L ++ (d,r,1)::TRIO.shiftr01 (d+1) 0 A := by simp [band]
    have harg (A : Mat) (u : T) (ho : isOT u = true) :
        arg (L ++ [(A,u)]) = add (arg L) (omega u) := by
      rw [arg,List.map_append,List.map_singleton,argument_snoc hp.arg_small.1.ot ho];rfl
    rw [snoc] at hi ⊢
    rw [harg _ _ hx.ot]
    have hg : arg L < add (arg L) (omega x) := by simpa using Ytosk.add_lt_add_left (arg L) hx.positive
    by_cases h : i ≤ (band d r L).length
    · rw [List.take_append_of_le_length h]
      rcases h.eq_or_lt with e|h
      · exact ⟨_,by rw [e,List.take_length],hp,hg⟩
      obtain ⟨K,he,hk,hl⟩ := ih hp h
      exact ⟨K,he,hk,hl.trans hg⟩
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (by omega : (band d r L).length+1 ≤ i)
    rw [he,Nat.add_assoc] at hi ⊢
    have hm : m < M.length := by simp [TRIO.shiftr01] at hi;omega
    obtain ⟨hv,hl⟩ := short_tree ht hx.bound hm
    let y := evaluate (M.take m)
    refine ⟨L ++ [(M.take m,y)],?_,⟨?_,?_⟩,?_⟩
    · rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
        Nat.add_comm 1,List.take_succ_cons,snoc,TRIO.shiftr01,← List.map_take]
    · intro p h
      rcases List.mem_append.mp h with h|h
      · exact hp.1 _ h
      rw [List.mem_singleton.mp h];exact hv
    · intro p h
      rcases List.mem_append.mp h with h|h
      · exact hp.2 _ h
      rw [List.mem_singleton.mp h];exact hl.trans hx.bound
    rw [harg _ _ hv.data.2.2.ot]
    exact Ytosk.add_lt_add_left _ (omega_lt_omega hv.data.2.2.ot hx.ot hl)

theorem tail_part (hd : Placed 0 L) (hi : 0 < i) (hl : i < (tailBlock j L).length) :
    ∃ K, (tailBlock j L).take i = tailBlock j K ∧ Placed 0 K ∧ unit K < unit L := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [tailBlock,List.length_cons] at hl
    obtain ⟨K,he,hk,hh⟩ := arg_part hd (Nat.lt_of_succ_lt_succ hl)
    refine ⟨K,?_,hk,omega_lt_omega hk.arg_small.1.ot hd.arg_small.1.ot hh⟩
    rw [tailBlock,tailBlock,List.take_succ_cons,he]

#print axioms tail_part
end Ytosk.Inverse.Index


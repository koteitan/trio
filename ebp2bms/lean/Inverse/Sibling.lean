import Inverse.LowRange

/-! # Short standard extensions from a higher sibling in the BM4 order -/
namespace Ytosk.Inverse.Sibling
open T Forest Graft
open scoped Classical
open Principal (standard)
variable {P M : Mat} {a c : Nat × Nat × Nat} {r d e i : Nat}

theorem take (hs : standard M) {i : Nat} : standard (M.take i) := by
  obtain ⟨A,ha⟩ := Groups.prefix_state (E := ⟨_,hs⟩) (List.take_append_drop i M).symm
  rw [← ha]; exact A.2

theorem extend (hs : standard M) (hp : M.take i = P) (hi : i < M.length) (hc : col M i = c) :
    M.take (i+1) = P ++ [c] ∧ standard (P ++ [c]) := by
  have he : M.take (i+1) = P ++ [c] := by
    rw [← hp,← hc,show col M i = M[i] by simp [col,List.getD_eq_getElem?_getD,hi],
      List.take_append_getElem]
  exact ⟨he,he ▸ take hs⟩

structure Copy (M P : Mat) (r d e : Nat) : Prop where
  pre : M.take P.length = P
  len : M.length = P.length+1
  pos : r < P.length
  step : expand M 2 = TRIO.gexp M r (P.length-r) d e 2

theorem copy (ht : TRIO.srow (P ++ [a]) P.length = i)
    (hp : par (P ++ [a]) i P.length = some r) (ha : 0 < a.1)
    (h0 : (if 0 < i then a.1 - entry (P ++ [a]) 0 r else 0) = d)
    (h1 : (if 1 < i then a.2.1 - entry (P ++ [a]) 1 r else 0) = e) :
    Copy (P ++ [a]) P r d e := by
  have hl := par_lt _ _ _ _ hp
  have hn : (P ++ [a]).length = P.length+1 := by simp
  have he : (P ++ [a]).length-1 = P.length := by omega
  have hx : col (P ++ [a]) P.length = a := Blocks.col_right P [a] 0
  have hh : par (P ++ [a]) (TRIO.srow (P ++ [a]) ((P ++ [a]).length-1))
      ((P ++ [a]).length-1) = some r := by rwa [he,ht]
  refine ⟨List.take_left,hn,hl,?_⟩
  rw [expand_eq_gexp _ _ (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hx] at this; omega) hh,he,ht,
    ← entry_eq,← entry_eq,← entry_eq,← entry_eq,e0_of_col hx,e1_of_col hx,h0,h1]

namespace Copy
variable (h : Copy M P r d e)
include h

theorem len' : r+(P.length-r)+1 = M.length := by have := h.pos; rw [h.len]; omega

theorem pre' : (expand M 2).take P.length = P := by
  have hh := gexp_take_x (d0 := d) (d1 := e) (m := 2) h.len' (by decide)
  rw [Nat.add_sub_of_le h.pos.le,h.pre] at hh
  rw [h.step,hh]

theorem after (hi : i < P.length-r) :
    P.length+i < (expand M 2).length ∧
    col (expand M 2) (P.length+i) =
      (entry M 0 (r+i)+d, entry M 1 (r+i)+(if TRIO.le1 M r (r+i) then e else 0),
        entry M 2 (r+i)) := by
  rw [h.step]
  constructor
  · rw [TRIO.gexp_length h.len']; omega
  have he := TRIO.gexp_getD_mir (d0 := d) (d1 := e) (n := 2) (k := 1) h.len' (by decide) hi
  rw [one_mul,← Nat.add_assoc,Nat.add_sub_of_le h.pos.le] at he
  simpa only [col,← entry_eq,one_mul] using he

theorem first (hs : standard M) (ha : col M r = a) :
    (expand M 2).take (P.length+1) = P ++ [(a.1+d,a.2.1+e,a.2.2)] ∧
    standard (P ++ [(a.1+d,a.2.1+e,a.2.2)]) := by
  have := h.pos
  obtain ⟨hi,he⟩ := h.after (by omega : 0 < P.length-r)
  rw [Nat.add_zero,Nat.add_zero,if_pos (TRIO.le1_refl (by rw [h.len]; omega)),
    e0_of_col ha,e1_of_col ha,e2_of_col ha] at he
  exact extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ h.pre' hi he
end Copy

theorem row (P : Mat) (a : Nat × Nat × Nat) :
    TRIO.srow (P ++ [a]) P.length = (if 0 < a.2.2 then 2 else if 0 < a.2.1 then 1 else 0) := by
  have he : col (P ++ [a]) P.length = a := Blocks.col_right P [a] 0
  unfold TRIO.srow
  rw [← entry_eq,← entry_eq,e2_of_col he,e1_of_col he]

theorem lift_two (ha : Atomic P) (hl : 1 < P.length) (hf : col P 1 = (1,1,1))
    (hs : standard (P ++ [(1,1,1)])) : standard (diag P ++ [(2,2,1)]) := by
  let N := P ++ [(1,1,1)]
  have hz : col N 0 = (0,0,0) := Principal.head (⟨N,hs⟩ : trio.State)
  have hv : col N P.length = (1,1,1) := Blocks.col_right P [(1,1,1)] 0
  have h1 : col N 1 = (1,1,1) := by rw [← col_take _ hl,show N.take P.length = P from List.take_left,hf]
  have hp : par N 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col hv,e0_of_col hz]
    refine ⟨by omega,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ hj',show N.take P.length = P from List.take_left]
    exact ha.2 _ hj hj'
  have hp' : par N 1 P.length = some 0 := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col hz,e1_of_col hv]; decide)]
  have hh : par N 2 P.length = some 0 := by
    rw [par,hp',climb,if_pos (by rw [e2_of_col hz,e2_of_col hv]; decide)]
  have he : Copy N P 0 1 1 := copy (row _ _) hh (by decide)
    (by rw [e0_of_col hz]; rfl) (by rw [e1_of_col hz]; rfl)
  obtain ⟨hh',hc⟩ := he.after (by omega : 1 < P.length-0)
  have hu : TRIO.le1 N 0 1 := by
    have hb : 1 < N.length := by simp [N]; omega
    refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
    have hy : par N 0 1 = some 0 := by
      rw [par0_spec,e0_of_col hz,e0_of_col h1]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    rw [par,hy,climb,if_pos (by rw [e1_of_col hz,e1_of_col h1]; decide)]
  rw [if_pos hu,e0_of_col h1,e1_of_col h1,e2_of_col h1] at hc
  exact (extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (he.first hs hz).1 hh' hc).2

theorem last_diag (P : Mat) (c : Nat × Nat × Nat) :
    col (diag P ++ [c]) P.length = (1,1,0) := by
  rw [diag,List.append_assoc]; exact Blocks.col_right P [(1,1,0),c] 0

theorem last_parent (P : Mat) (c : Nat × Nat × Nat) (h : 1 < c.1) :
    par (diag P ++ [c]) 0 (diag P).length = some P.length := by
  have he : col (diag P ++ [c]) (diag P).length = c := Blocks.col_right _ [c] 0
  rw [par0_spec,e0_of_col he,e0_of_col (last_diag P c),diag_len]
  exact ⟨by omega,h,by intro i hi hi'; omega⟩

theorem last_parent_one (P : Mat) (c : Nat × Nat × Nat) (h : 1 < c.1) (h' : 1 < c.2.1) :
    par (diag P ++ [c]) 1 (diag P).length = some P.length := by
  have he : col (diag P ++ [c]) (diag P).length = c := Blocks.col_right _ [c] 0
  rw [par,last_parent P c h,climb,if_pos (by rw [e1_of_col he,e1_of_col (last_diag P c)]; simpa)]

theorem limit_std (ha : Atomic P) (hl : 1 < P.length) (hf : col P 1 = (1,1,1))
    (hs : standard (P ++ [(1,1,1)])) : standard (Low.limit P) := by
  have he := lift_two ha hl hf hs
  have hp : par (diag P ++ [(2,2,1)]) 2 (diag P).length = some P.length := by
    have hc : col (diag P ++ [(2,2,1)]) (diag P).length = (2,2,1) :=
      Blocks.col_right _ [(2,2,1)] 0
    rw [par,last_parent_one _ _ (by decide) (by decide),climb,
      if_pos (by rw [e2_of_col hc,e2_of_col (last_diag _ _)]; decide)]
  have h1 : Copy (diag P ++ [(2,2,1)]) (diag P) P.length 1 1 :=
    copy (row _ _) hp (by decide)
      (by rw [e0_of_col (last_diag _ _)]; rfl) (by rw [e1_of_col (last_diag _ _)]; rfl)
  have h2 : Copy (diag P ++ [(2,2,0)]) (diag P) P.length 1 0 :=
    copy (row _ _) (last_parent_one _ _ (by decide) (by decide)) (by decide)
      (by rw [e0_of_col (last_diag _ _)]; rfl) rfl
  exact (h2.first (h1.first he (last_diag _ _)).2 (last_diag _ _)).2


structure Fork (P : Mat) (r : Nat) : Prop where
  pos : 0 < r
  bound : r < P.length
  col_r : col P r = (1,1,1)
  tail : ∀ j, r < j → j < P.length → 2 ≤ entry P 0 j

namespace Fork
variable (h : Fork P r)
include h

theorem edge (a : Nat × Nat × Nat) : col (P ++ [a]) r = (1,1,1) := by
  rw [← col_take _ h.bound,List.take_left,h.col_r]

theorem parent (ha : a.1 = 2) : par (P ++ [a]) 0 P.length = some r := by
  have he : col (P ++ [a]) P.length = a := Blocks.col_right _ [a] 0
  rw [par0_spec,e0_of_col he,ha,e0_of_col (h.edge _)]
  refine ⟨h.bound,by decide,?_⟩
  intro j hj hj'
  rw [← entry_take _ _ hj',List.take_left]; exact h.tail _ hj hj'

theorem one (hat : Atomic P) (ha : a.1 = 2) (hb : a.2.1 = 1)
    (hz : col (P ++ [a]) 0 = (0,0,0)) : par (P ++ [a]) 1 P.length = some 0 := by
  have he : col (P ++ [a]) P.length = a := Blocks.col_right _ [a] 0
  have hp : par (P ++ [a]) 0 r = some 0 := by
    rw [par0_spec,e0_of_col hz,e0_of_col (h.edge _)]
    refine ⟨h.pos,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ (hj'.trans h.bound),List.take_left]
    exact hat.2 _ hj (hj'.trans h.bound)
  have hl := h.bound
  have hh : 0 < P.length := by omega
  rw [par,h.parent ha,climb,if_neg (by rw [e1_of_col (h.edge _),e1_of_col he,hb]; decide),hp]
  conv_lhs => arg 3; rw [← Nat.sub_add_cancel hh]
  rw [climb,if_pos (by rw [e1_of_col hz,e1_of_col he,hb]; decide)]

theorem siblings (hat : Atomic P) (hs : standard (P ++ [(2,1,1)])) :
    standard (P ++ [(2,1,0)]) ∧ standard (P ++ [(2,0,0)]) ∧ standard (P ++ [(1,1,1)]) := by
  have hz := Principal.head (⟨_,hs⟩ : trio.State)
  change col (P ++ [(2,1,1)]) 0 = (0,0,0) at hz
  have hc : col (P ++ [(2,1,1)]) P.length = (2,1,1) := Blocks.col_right _ [(2,1,1)] 0
  have hp : par (P ++ [(2,1,1)]) 2 P.length = some 0 := by
    rw [par,h.one hat rfl rfl hz,climb,if_pos (by rw [e2_of_col hz,e2_of_col hc]; decide)]
  have h1 : Copy (P ++ [(2,1,1)]) P 0 2 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col hz]; rfl) (by rw [e1_of_col hz]; rfl)
  have hs' : standard (P ++ [(2,1,0)]) := (h1.first hs hz).2
  have hz' : col (P ++ [(2,1,0)]) 0 = (0,0,0) := Principal.head (⟨_,hs'⟩ : trio.State)
  have h2 : Copy (P ++ [(2,1,0)]) P 0 2 0 :=
    copy (row _ _) (h.one hat rfl rfl hz') (by decide) (by rw [e0_of_col hz']; rfl) rfl
  have hs'' : standard (P ++ [(2,0,0)]) := (h2.first hs' hz').2
  have h3 : Copy (P ++ [(2,0,0)]) P r 0 0 :=
    copy (row _ _) (h.parent rfl) (by decide) rfl rfl
  exact ⟨hs',hs'',(h3.first hs'' (h.edge _)).2⟩
end Fork
#print axioms limit_std
#print axioms Fork.siblings
end Ytosk.Inverse.Sibling

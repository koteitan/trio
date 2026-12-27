import Inverse.Denote

/-! # Expansion of the two possible endings of a nested forest -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree)
open Principal (standard)
variable {P A M N L : Mat} {x b : T} {d n : Nat} {F : T → T}

def cap (A : Mat) (d : Nat) := A ++ [(d,1,0)]

theorem Hole.expand_cap (h : Hole P b A d F) (ha : Atomic P)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) n = (List.range n).flatMap (fun j =>
      A.map (fun c => (c.1+j*d,c.2))) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨p,hp⟩ := h.seat hi ha List.take_left
  have hlen : (cap A d).length = A.length+1 := by simp [cap]
  have hl := hp.prev
  have hc : col (cap A d) A.length = (d,1,0) := Blocks.col_right _ [(d,1,0)] 0
  have he : (cap A d).length - 1 = A.length := by omega
  have ht : TRIO.srow (cap A d) ((cap A d).length - 1) = 1 := by rw [he,cap,Sibling.row]; rfl
  have hx : par (cap A d) (TRIO.srow (cap A d) ((cap A d).length - 1)) ((cap A d).length - 1) =
      some 0 := by rw [ht,he]; exact hp.parent_one hi (by omega) hc
  rw [expand_eq_gexp _ n (by omega) (fun e => by
    have := e.2.1; rw [he,← entry_eq,e1_of_col hc] at this; contradiction) hx, ht,he]
  have hg (k : Nat) : TRIO.gcopy (cap A d) 0 A.length d 0 k =
      A.map (fun c => (c.1+k*d,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < A.length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (cap A d) j = A[j] := by
      rw [← col_take _ hl,cap,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k*d,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col hc,TRIO.gexp,TRIO.gcopies,hg]

theorem Hole.cap_step (h : Hole P b A d F) (ha : Atomic P)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) (n+1) = A ++ liftBy d (expand (cap A d) n) := by
  rw [h.expand_cap ha hs,h.expand_cap ha hs,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map,lift_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

theorem move (d : Nat) (A : Mat) (h : Third.Moves M) (n : Nat) :
    Third.Moves (A ++ liftBy (d+1) M) ∧
    expand (A ++ liftBy (d+1) M) n = A ++ liftBy (d+1) (expand M n) := by
  induction d generalizing A with
  | zero => exact ⟨h.graft_step.1,h.graft_step.2 _⟩
  | succ d ih =>
    obtain ⟨ht,he⟩ := ih []
    change Third.Moves (liftBy (d+1) M) at ht
    change expand (liftBy (d+1) M) n = _ at he
    change Third.Moves (graft A (liftBy (d+1) M)) ∧
      expand (graft A (liftBy (d+1) M)) n = graft A (liftBy (d+1) (expand M n))
    rw [ht.graft_step.2,he]; exact ⟨ht.graft_step.1,rfl⟩

theorem single (d : Nat) (A : Mat) (hn : M ≠ []) :
    expand (A ++ liftBy d M) 1 = A ++ liftBy d (expand M 1) := by
  have := List.length_pos_iff.mpr hn
  rw [expand_one,expand_one,lift_shift,lift_shift,List.length_append,TRIO.shiftr01,
    List.length_map,show A.length+M.length-1 = A.length+(M.length-1) by omega,
    List.take_append,← List.map_take]
  simp

theorem down (d : Nat) (hd : 0 < d) (A : Mat) {D S : trio.State}
    (hs : standard (A ++ liftBy d S.1)) (h : BMRank.rank D ≤ BMRank.rank S) :
    standard (A ++ liftBy d D.1) := by
  induction S using WellFounded.induction bm4_wf with
  | h S ih =>
    rcases h.eq_or_lt with hh|hh
    · rwa [Common.injective hh]
    have hn : S.1 ≠ [] := by intro hz; rw [BMRank.empty hz] at hh; exact not_lt_zero hh
    have step (i : Nat) : standard (expand (A ++ liftBy d S.1) i) :=
      ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    by_cases hz : col S.1 (S.1.length-1) = (0,0,0)
    · apply ih (trio.step S 1) ⟨hn,1,rfl⟩ _ (Criterion.lex_le (Peel.at_zero (Peel.lex.mp hh) hn hz))
      have hh' := step 1
      rw [single _ _ hn] at hh'
      exact hh'
    rw [BMRank.eqn S hn,Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    apply ih (trio.step S i) ⟨hn,i,rfl⟩ _ (Order.lt_succ_iff.mp hi)
    have hh' := step i
    cases d with
    | zero => omega
    | succ d =>
      rw [(move d A (Peel.move S hn hz) i).2] at hh'
      exact hh'


theorem same_copy (A M : Mat) (d j : Nat) :
    TRIO.gcopy (A ++ M ++ [(d+1,0,0)]) A.length M.length 0 0 j = M := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
    ite_self,Nat.add_zero,← entry_eq,← col_eq_entries]
  rw [← col_take _ (show A.length+i < (A++M).length by simp; omega),List.take_left,
    Blocks.col_right]
  simp [col,List.getD_eq_getElem?_getD,hi]

theorem repeat_step (A : Mat) (hw : Word (d+1) L x) (n : Nat) :
    expand (A ++ (d,1,0)::L ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,1,0)::L) := by
  let R := A ++ (d,1,0)::L
  let N := R ++ [(d+1,0,0)]
  have hl : R.length = A.length+1+L.length := by simp [R]; omega
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (d+1,0,0) := Blocks.col_right R [(d+1,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : A.length < R.length),show N.take R.length = R from List.take_left]
      have hv : col R A.length = (d,1,0) := Blocks.col_right _ ((d,1,0)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,1,0)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    exact hw.bound _ (by simp; omega) hi'
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,1,0)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,1,0)::L).length 0 0 j = (d,1,0)::L :=
    same_copy A _ _ j
  simp only [hd]

theorem duplicate (A : Mat) (hf : Full (d+1) L x)
    (ht : Tree M b) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (A ++ (d,1,0)::L ++ liftBy (d+1) M) n =
      A ++ (List.range n).flatMap (fun _ => (d,1,0)::(L ++ liftBy (d+1) (expand M 1))) := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  rw [← repeat_step A (hf.join (.ground (ht.child hm 1).1))]
  conv_lhs => rw [hd]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

#print axioms Hole.cap_step
#print axioms down
#print axioms duplicate
end Ytosk.Inverse.Woods

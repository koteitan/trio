import Inverse.BadgeRow
/-! # Copy boundaries in a forest with marked nodes -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}


def Located (A : Mat) (d : Nat) : Prop :=
  ∀ {N : Mat}, SInvX N → N.take A.length = A → ∃ p, Seat N p d A.length

theorem Located.child (h : Located A d) (hl : Floor (d+1) L) :
    Located (A ++ block r d L) (d+1) := by
  intro N hs he
  obtain ⟨p,hp⟩ := h hs (front he)
  have hh := congrArg List.length he
  simp only [block,List.length_take,List.length_append,List.length_cons] at hh
  have hc : col N A.length = (d,r+1,0) := by
    rw [← col_take _ (by simp [block] : A.length < (A ++ block r d L).length),he]
    exact Blocks.col_right _ (block r d L) 0
  refine ⟨_,(hp.child hs (by omega) hc).advance (by simp [block];omega) (by simp [block]) ?_⟩
  intro j hj hj'
  rw [← entry_take _ _ hj',he]
  rw [block,← List.singleton_append,← List.append_assoc] at hj' ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (A ++ [(d,r+1,0)]).length ≤ j by simp;omega)
  simp only [List.length_append] at hj'
  rw [← show ix (A++[(d,r+1,0)]) k = ((A++[(d,r+1,0)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
  exact hl (by omega)

theorem Slot.located (h : Slot P b A d F) (ha : Atomic P) : Located A d := by
  induction h with
  | root hf => exact fun hs he => ⟨_,Seat.start hs (hf.layout.atomic ha) he⟩
  | child _ hf ih => exact ih.child (r := 0) (fun h => marker_floor hf.layout h)

theorem locate_branch (h : Normal.Branch k a i A e y)
    (g : ∀ {L : Mat} {x : T}, Full i L x → Located (B++L) i) :
    Located (B++A) e := by
  induction h generalizing B with
  | leaf hp _ =>
    obtain ⟨_,hw⟩ := hp.positive
    exact g hw
  | @up a x b y i e r L R hp _ hl hf ih =>
    obtain ⟨_,hw⟩ := hp.positive
    have hh : Located (B++L) i := fun h => g hw h
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply ih
    intro M v hv
    rw [List.append_assoc,List.singleton_append]
    exact hh.child (layout hv.word).lower

theorem Located.expand_cap (h : Located A d)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) n = (List.range n).flatMap (fun j =>
      A.map (fun c => (c.1+j*d,c.2))) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨p,hp⟩ := h hi List.take_left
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

theorem Located.cap_step (h : Located A d)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) (n+1) = A ++ liftBy d (expand (cap A d) n) := by
  rw [h.expand_cap hs,h.expand_cap hs,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map,lift_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

open Woods (move down same_copy tree_rank tree_lt cofinal_tree by_fs)

theorem repeat_at (A : Mat) (hw : Floor (d+1) L) (n : Nat) :
    expand (A ++ (d,r+1,0)::L ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,0)::L) := by
  let R := A ++ (d,r+1,0)::L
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
      have hv : col R A.length = (d,r+1,0) := Blocks.col_right _ ((d,r+1,0)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,r+1,0)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (A ++ [(d,r+1,0)]).length ≤ i by simp;omega)
    simp only [List.length_append] at hi'
    rw [← show ix (A++[(d,r+1,0)]) k = ((A++[(d,r+1,0)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
    exact hw (by omega)
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,r+1,0)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,r+1,0)::L).length 0 0 j = (d,r+1,0)::L :=
    same_copy A _ _ j
  simp only [hd]

theorem duplicate_at (A : Mat) (hf : Row (d+1) L x)
    (ht : Tree M b) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (ho : isOT (app x b) = true) (n : Nat) :
    expand (A ++ (d,r+1,0)::(d+1,2,1)::L ++ liftBy (d+1) M) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,0)::(d+1,2,1)::(L ++ liftBy (d+1) (expand M 1))) := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have hh := (hf.before (ground (ht.child hm 1).1 _) (by
    exact isOT_app_left (by rw [Groups.successor ht hm hz,← app_assoc] at ho;exact ho))).shape
  rw [← repeat_at (r := r) A (fun h => marker_floor (r := 0) hh h)]
  conv_lhs => rw [hd]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]



theorem expand_mark (A : Mat) (d n : Nat) :
    expand (A ++ marked 0 (d+1) []) n = A ++ liftBy d (stairs n) := by
  let B := A ++ [(d+1,1,0)]
  let Q := B ++ [(d+2,2,1)]
  have hb : B.length = A.length+1 := by simp [B]
  have hl : Q.length = A.length+2 := by simp [Q,hb]
  have hh : Q.length-1 = B.length := by omega
  have hc : col Q B.length = (d+2,2,1) := Blocks.col_right _ [(d+2,2,1)] 0
  have hd : col Q A.length = (d+1,1,0) := by
    rw [← col_take _ (show A.length < B.length by omega),show Q.take B.length = B from List.take_left]
    exact Blocks.col_right _ [(d+1,1,0)] 0
  have ht : TRIO.srow Q (Q.length-1) = 2 := by rw [hh,show Q = B ++ [(d+2,2,1)] from rfl,Sibling.row]; rfl
  have hp : par Q (TRIO.srow Q (Q.length-1)) (Q.length-1) = some A.length := by
    have h0 : par Q 0 B.length = some A.length := by
      rw [par0_spec,e0_of_col hd,e0_of_col hc]
      exact ⟨by omega,by omega,by intro j hj hj';omega⟩
    have h1 : par Q 1 B.length = some A.length := by
      rw [par,h0,climb,if_pos (by rw [e1_of_col hd,e1_of_col hc];decide)]
    rw [ht,hh,par,h1,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc]; decide)]
  rw [show A ++ marked 0 (d+1) [] = Q by simp [Q,B,marked]]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [hh,← entry_eq,e0_of_col hc] at this; omega) hp,ht,hh]
  have hg (k : Nat) : TRIO.gcopy Q A.length 1 1 1 k = [(d+1+k,1+k,0)] := by
    simp [TRIO.gcopy,← entry_eq,e0_of_col hd,e1_of_col hd,e2_of_col hd,
      TRIO.le1_refl (by omega : A.length < Q.length)]
  have hx : Q.take A.length = A := by simp [Q,B,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hb,hx,TRIO.gcopies,hg,stairs,lift_shift,TRIO.shiftr01]
  induction List.range n with
  | nil => rfl
  | cons _ _ ih => simp [ih];omega

#print axioms expand_mark
end Ytosk.Inverse.Badge

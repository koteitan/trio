import Inverse.MountainBranch
/-! # Copies and the first cofinality change in a marked forest -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)

open Normal (index next_copy repetition diag_arg)

theorem Run.lift (h : Run g a d L x b) (n : Nat) : Run g a (d+n) (liftBy n L) x b := by
  induction h with
  | nil => rw [lift_nil]; exact .nil
  | mark h => rw [row_lift];exact .mark h
  | root ho => rw [lift_nil];exact .root ho
  | @snoc a x b w u v r d L R M _ _ ht ho hf ih ih' =>
    rw [show d+1+n = d+n+1 by omega] at ih'
    simpa [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using ih.snoc ih' ht ho hf

theorem Piece.lift (h : Piece g k d M v) (n : Nat) : Piece g k (d+n) (liftBy n M) v := by
  obtain ⟨L,x,rfl,hr,ho⟩ := h
  refine ⟨liftBy n L,x,by simp [lift_shift,TRIO.shiftr01],?_,ho⟩
  rw [show d+n+1 = d+1+n by omega]; exact hr.lift _

theorem Branch.depth (h : Branch g k a d A e y) : d ≤ e := by
  induction h with
  | leaf => exact le_rfl
  | up _ _ _ _ ih => exact Nat.le_of_succ_le ih

structure Start (g : T) (k : Nat) (d e : Nat) (A : Mat) (y v : T) : Prop where
  branch : Branch g (k+1) (idx k) (d+1) A e y
  term : Piece g k d (block k d A) v
  drop : Lhd z v y
  bound : v ≤ fs y z

theorem Branch.start (h : Branch g (k+1) (idx k) (d+1) A e y) :
    ∃ v, Start g k d e A y v := by
  obtain ⟨x,v,hr,ho,hh,_,hl,_⟩ := h.drop (isOT_natT _)
  exact ⟨v,h,⟨_,_,rfl,hr,ho⟩,hh,hl⟩

namespace Start
variable (h : Start g k d e A y v)
include h

theorem seed (ha : a ≤ idx k) (ho : isOT (psi a y z) = true) :
    SeedOK a y (idx k) (node k v) :=
  seedOK_of_lhd ho h.branch.data.2.1 ha.not_gt h.term.ot h.bound h.drop

theorem iterate (n : Nat) :
    ∃ w, Piece g k d (repetition k d e A (n+1)) w ∧ gamS (idx k) y (node k v) n = node k w := by
  induction n with
  | zero =>
    have he : repetition k d e A 1 = block k d A := by
      rw [repetition,next_copy,show copies (block k d A) (e-d) 0 = [] from rfl,lift_nil,List.append_nil]
    exact ⟨v,he.symm ▸ h.term,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hh := hw.lift (e-d)
    rw [Nat.add_sub_of_le (Nat.le_of_succ_le h.branch.depth)] at hh
    have ho := h.branch.data.1
    have hc : cof y = .big (idx k) := h.branch.data.2.1
    have ht := isOT_diag_seed ho hc (lt_irrefl' _) (h.seed le_rfl ho) n
    rw [he] at ht
    obtain ⟨x,hx⟩ := h.branch.fill le_rfl hh ht
    refine ⟨fs y (node k w),⟨_,_,?_,hx,ht⟩,by rw [gamS,he];rfl⟩
    rw [repetition,next_copy]; rfl

end Start
variable {j : Nat}
theorem parent_zero (h : Run g a (d+1) L x b) (he : N.take (A ++ (d,r+1,0)::L).length =
    A ++ (d,r+1,0)::L) (hd : entry N 0 (A ++ (d,r+1,0)::L).length = d+1) :
    par N 0 (A ++ (d,r+1,0)::L).length = some A.length ∧
    entry N 1 A.length = r+1 := by
  have hc : col N A.length = (d,r+1,0) := by
    rw [← col_take _ (by simp : A.length < (A ++ (d,r+1,0)::L).length),he]
    exact Blocks.col_right _ ((d,r+1,0)::L) 0
  refine ⟨?_,e1_of_col hc⟩
  rw [par0_spec,hd,e0_of_col hc]
  refine ⟨by simp,by omega,?_⟩
  intro j hj hj'
  rw [← entry_take _ _ hj',he]
  rw [← List.singleton_append,← List.append_assoc] at hj' ⊢
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show (A ++ [(d,r+1,0)]).length ≤ j by simp;omega)
  simp only [List.length_append] at hj'
  rw [← show ix (A++[(d,r+1,0)]) m = ((A++[(d,r+1,0)]) : Mat).length+m from rfl,
    ex0 (by omega : m < L.length)]
  exact h.floor (by omega)

variable {q : Nat}
theorem Branch.climb_to (h : Branch g k a i A e y)
    (hi : i = d+1) (he : N.take (P ++ block s d A).length = P ++ block s d A)
    (hd : entry N 0 (P ++ block s d A).length = e)
    (hn : (P ++ block s d A).length < n)
    (hp : ∀ m > P.length, climb (par N 0) (fun j => decide (entry N 1 j < k+1))
        m (some P.length) = some q) :
    climb (par N 0) (fun j => decide (entry N 1 j < k+1))
      n (par N 0 (P ++ block s d A).length) = some q := by
  induction h generalizing P d s with
  | @leaf a x b i L hr hf =>
    subst i
    rw [block,(parent_zero hr he hd).1]
    exact hp n (by simp [block] at hn;omega)
  | @up a x b y i e r L R hr h hl hf ih =>
    subst i
    have he' : P ++ block s d (L ++ (d+1,r+1,0)::R) =
        (P ++ block s d L) ++ block r (d+1) R := by simp [block]
    rw [he'] at he hd hn ⊢
    apply ih rfl he hd hn
    intro m hm
    have hc : col N (P ++ block s d L).length = (d+1,r+1,0) := by
      rw [← col_take _ (by simp [block] :
        (P ++ block s d L).length < ((P ++ block s d L) ++ block r (d+1) R).length),he]
      exact Blocks.col_right _ (block r (d+1) R) 0
    have hh := (parent_zero hr (front he) (e0_of_col hc)).1
    have hk : k < r+1 := by
      by_contra! he
      exact hl.not_ge (Strip.mono.monotone he)
    cases m with
    | zero => omega
    | succ m =>
      rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hc];omega),block,hh]
      exact hp _ (by simp [block] at hm;omega)

theorem Branch.level (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) : k ≤ s+1 := by
  by_contra! hl
  let N := P ++ block s d A ++ [(e,k+1,0)]
  have hn : standard N := by simpa [N,block] using hs
  have hi := (sInvX_std' hn.1).resolve_left hn.2
  have hc : col N (P ++ block s d A).length = (e,k+1,0) := Blocks.col_right _ [(e,k+1,0)] 0
  have hp : col N P.length = (d,s+1,0) := by
    rw [show N = P ++ (d,s+1,0)::(A ++ [(e,k+1,0)]) by simp [N,block]]
    exact Blocks.col_right _ ((d,s+1,0)::(A ++ [(e,k+1,0)])) 0
  have hh : par N 1 (P ++ block s d A).length = some P.length := by
    rw [par,e1_of_col hc]
    apply h.climb_to rfl List.take_left (e0_of_col hc) (Nat.lt_succ_self _)
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hp];omega)]
  have := pred_level hi hh
  rw [e1_of_col hp,e1_of_col hc] at this;omega


theorem Branch.expand (h : Branch g (k+1) (idx k) (d+1) A e y) (P : Mat) (n : Nat) :
    Ytosk.expand (P ++ block k d (A ++ [(e,k+2,0)])) n =
      P ++ repetition k d e A n := by
  have he : block k d (A ++ [(e,k+2,0)]) = block k d A ++ [(e,k+2,0)] := rfl
  rw [he,← List.append_assoc]
  apply Badge.expand_copy (k := d) (r := k) ⟨by simp [block],rfl⟩
  let N := P ++ block k d A ++ [(e,k+2,0)]
  have hc : col N (P ++ block k d A).length = (e,k+2,0) := Blocks.col_right _ [(e,k+2,0)] 0
  have hp : col N P.length = (d,k+1,0) := by
    rw [show N = P ++ (d,k+1,0)::(A ++ [(e,k+2,0)]) by simp [N,block]]
    exact Blocks.col_right _ ((d,k+1,0)::(A ++ [(e,k+2,0)])) 0
  change par N 1 _ = _
  rw [par,e1_of_col hc]
  apply h.climb_to rfl List.take_left (e0_of_col hc) (Nat.lt_succ_self _)
  intro m hm
  cases m with
  | zero => omega
  | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hp];omega)]

def Active (g : T) (r d : Nat) (M : Mat) (y : T) : Prop :=
  Piece g r d M y ∧ ∃ k i e A t v u, Start g k i e A t v ∧
    u ≤ idx k ∧ DiagAt u t (idx k) (node r y) ∧ Tail (idx k) y ∧
    ∀ n, ∃ j ≥ n, ∃ R, Piece g r d R (fsD y (index k t v j)) ∧
      ∀ P, expand (P ++ M) (n+2) = P ++ R

theorem Branch.active (h : Branch g (k+1) (idx k) (d+1) A e y) :
    Active g k d (block k d (A ++ [(e,k+2,0)])) y := by
  obtain ⟨v,hv⟩ := h.start
  obtain ⟨x,hx⟩ := h.full
  obtain ⟨ho,hc,ht⟩ := h.data
  have hn : y ≠ z := by intro e; rw [e] at hc; contradiction
  refine ⟨⟨_,_,rfl,hx,ho⟩,k,d,e,A,y,v,idx k,hv,le_rfl,.here hn hc (lt_irrefl' _),ht,?_⟩
  intro n
  obtain ⟨w,hw,he⟩ := hv.iterate (n+1)
  rw [gamS] at he
  refine ⟨n,le_rfl,_,?_,fun P => h.expand P _⟩
  rw [fsD_eq_fs hc,index,(psi.inj he).2.1]
  exact hw

theorem Piece.up (hp : Run g (idx s) (d+1) L x b) (h : Piece g r (d+1) M y)
    (hf : Link (idx s) x b r y) :
    Piece g s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨Q,w,rfl,hr,_⟩ := h
  exact ⟨_,_,rfl,hp.attach hr hf,hf.parent⟩

theorem Active.up (hp : Run g (idx s) (d+1) L x b) (h : Active g r (d+1) M y)
    (hf : Link (idx s) x b r y) :
    Active g s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  obtain ⟨u',hl',hd'⟩ := hf.next_diag hd hl hy hns
  refine ⟨hg.up hp hf,k,i,e,A,t,v,u',hs,hl',hd',hf.tail ht hy hns,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs.seed hu ho) hd hl ht j
  refine ⟨l,hj.trans hjl,block s d (L++R),?_,?_⟩
  · rw [hh]; exact hr.up hp hf'
  intro P
  simpa [block,List.append_assoc] using he (P ++ block s d L)

theorem Active.bounds (h : Active g r d M y) :
    cof (node r y) = .omega ∧ ∀ n, ∃ R w, Piece g r d R w ∧
    (∀ P, expand (P ++ M) (n+2) = P ++ R) ∧
    fs (node r y) (natT n) ≤ node r w ∧ node r w < node r y := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  refine ⟨hd.cof_omega,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  refine ⟨R,_,hr,he,?_⟩
  have hlo := hd.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) hj)
  have hhi := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hlo hhi
  exact ⟨hlo,hhi⟩


theorem Run.atomic (h : Run g z 1 L x b) (ha : Atomic P) : Atomic (P++L) := by
  have hh := h.read.1 (Badge.ground empty_tree _) (by simpa using h.ot)
  rw [lift_nil,List.append_nil] at hh
  generalize app x z = u at hh
  cases hh with
  | root hr => exact hr.shape.atomic ha

theorem Branch.locate (h : Branch g k a i A e y)
    (hl : ∀ {L : Mat} {x b : T}, Run g a i L x b → Located (B++L) i) :
    Located (B++A) e := by
  induction h generalizing B with
  | leaf hp _ => exact hl hp
  | @up a x b y i e r L R hp _ _ _ ih =>
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply ih
    intro M v u hv
    rw [List.append_assoc,List.singleton_append]
    exact Badge.Located.child (hl hp) hv.floor

theorem Branch.root_level (h : Branch g k z 1 A e y) (ha : Atomic P)
    (hs : standard (P ++ A ++ [(e,k+1,0)])) : k = 0 := by
  let N := P ++ A ++ [(e,k+1,0)]
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N (P++A).length = (e,k+1,0) := Blocks.col_right _ [(e,k+1,0)] 0
  have hp : par N 1 (P++A).length = some 0 := by
    rw [par,e1_of_col hc]
    have hx : N.take (P++A).length = P++A := List.take_left
    generalize hh : (P++A).length+1 = n
    have hn : (P++A).length < n := by omega
    clear hh
    have he := e0_of_col hc
    clear hc
    generalize hN : N = M at *
    clear hN hs
    cases h with
    | leaf hr _ =>
      rw [(Seat.start hi (hr.atomic ha) hx).parent he]
      cases n with
      | zero => omega
      | succ n => rw [climb,if_pos (by rw [decide_eq_true_eq,hi.r01 _ hi.e00];omega)]
    | @up _ x b y _ e r L R hr hb hl hf =>
      rw [← List.append_assoc] at hx he hn ⊢
      apply hb.climb_to (P := P++L) (s := r) rfl hx he hn
      intro m hm
      have hh : col M (P++L).length = (1,r+1,0) := by
        rw [← col_take _ (by simp : (P++L).length < (P++L++(1,r+1,0)::R).length),hx]
        exact Blocks.col_right _ ((1,r+1,0)::R) 0
      have hh' := Seat.start hi (hr.atomic ha) (front hx)
      have hk : k < r+1 := by
        by_contra! he
        exact hl.not_ge (Strip.mono.monotone he)
      have := hh'.prev
      cases m with
      | zero => omega
      | succ m =>
        rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hh];omega),hh'.parent (e0_of_col hh)]
        cases m with
        | zero => omega
        | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,hi.r01 _ hi.e00];omega)]
  have hh := pred_level hi hp
  change entry N 1 _ = entry N 1 _ + 1 at hh
  rw [hi.r01 _ hi.e00,e1_of_col hc] at hh;omega

#print axioms Active.up
#print axioms Branch.root_level
end Ytosk.Inverse.Mountain

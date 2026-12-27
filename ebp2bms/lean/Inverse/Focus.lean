import Inverse.Woods

/-! # Locating the active summand and its ancestors -/
namespace Ytosk.Inverse.Woods
open T Forest Graft
open Stack (Tree)
open Groups (liftBy lift_length)
variable {P A B M N L R : Mat} {x y u b : T} {d i j p : Nat} {F : T → T}

def Focus (P : Mat) (b : T) (N : Mat) (v : T) :=
  ∃ A d F, Hole P b A d F ∧
    ((N = A ++ [(d,1,0)] ∧ v = F (Om one)) ∨
      ∃ M x, Tree M x ∧ M ≠ [] ∧ N = A ++ liftBy d M ∧ v = F x)

theorem focus_one {A M : Mat} {d : Nat} {F : T → T} {x : T} (h : Hole P b A d F) (hw : Word (d+1) M x) :
    Focus P b (A ++ (d,1,0)::M) (F (Low.part x)) := by
  induction M using (measure List.length).wf.induction generalizing A d F x with
  | h M ih =>
    rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
    · exact ⟨_,_,_,h.child hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
    cases hf with
    | nil => exact ⟨_,_,_,h,.inl ⟨rfl,rfl⟩⟩
    | @snoc L R u v hl hr =>
      simpa using ih R (by change R.length < (L ++ (d+1,1,0)::R).length; simp; omega) (h.child hl) hr

theorem focus (h : Represents P b N x) : N = P ∧ x = psi z b z ∨ Focus P b N x := by
  obtain ⟨M,y,hw,rfl,rfl⟩ := h
  rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
  · exact .inr ⟨_,_,_,.root hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
  cases hf with
  | nil => exact .inl (by simp)
  | snoc hl hr =>
    right; simpa using focus_one (Hole.root (P := P) (b := b) hl) hr

theorem lift_entry (d : Nat) (hi : i < M.length) : entry (liftBy d M) 0 i = entry M 0 i+d := by
  rw [Groups.lift_shift]
  simp [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hi]

theorem Word.lower (h : Word d M x) (hi : i < M.length) : d ≤ entry M 0 i := by
  induction h generalizing i with
  | ground ht =>
    rw [lift_length] at hi
    rw [lift_entry _ hi]; omega
  | @cons d L R a b _ _ ih ih' =>
    cases i with
    | zero => exact le_rfl
    | succ i =>
      simp only [List.length_cons,List.length_append] at hi
      change d ≤ entry (L ++ R) 0 i
      by_cases hl : i < L.length
      · rw [← entry_take _ _ hl,List.take_left]
        exact le_trans (by omega) (ih hl)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
      rw [← show ix L i = L.length+i from rfl,ex0 (by omega : i < R.length)]; exact ih' (by omega)

theorem Word.bound (h : Word d M x) (A : Mat) (hi : A.length ≤ i) (hh : i < (A++M).length) :
    d ≤ entry (A++M) 0 i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [List.length_append] at hh
  rw [← show ix A i = A.length+i from rfl,ex0 (by omega : i < M.length)]; exact h.lower (by omega)

theorem Word.atomic (h : Word 1 M x) (ha : Atomic P) : Atomic (P ++ M) := by
  refine ⟨by simp [ha.1],?_⟩
  intro i hi hl
  rcases lt_or_ge i P.length with hp|hp
  · rw [← entry_take _ _ hp,List.take_left]; exact ha.2 i hi hp
  exact h.bound P hp hl

theorem Hole.atomic (h : Hole P b A d F) (ha : Atomic P) : Atomic A := by
  obtain ⟨M,x,hw,rfl,_⟩ := h.empty
  exact hw.atomic ha

structure Seat (N : Mat) (p d i : Nat) : Prop where
  prev : p < i
  size : i ≤ N.length
  height : entry N 0 p + 1 = d
  after : ∀ j, p < j → j < i → d ≤ entry N 0 j
  clean : ∀ j, Anc0 N j p → entry N 2 j = 0
  one : p = 0 ∨ entry N 1 p = 1 ∧ par N 1 p = some 0

namespace Seat
variable (h : Seat N p d i)
include h

theorem parent (he : entry N 0 i = d) : par N 0 i = some p := by
  rw [par0_spec,he,← h.height]
  exact ⟨h.prev,by omega,fun j hj hj' => h.height.symm ▸ h.after _ hj hj'⟩

theorem parent_one (hs : SInvX N) (_hl : i < N.length) (he : col N i = (d,1,0)) :
    par N 1 i = some 0 := by
  have hp := h.parent (e0_of_col he)
  rcases h.one with rfl|⟨hx,hy⟩
  · rw [par,hp,climb,if_pos (by rw [hs.r01 _ hs.e00,e1_of_col he]; decide)]
  obtain ⟨hmem,hlt,hmax⟩ := (par1_some_iff N p 0).mp hy
  rw [par1_some_iff,ancL_eq hp,(e1_of_col he).trans hx.symm]
  refine ⟨List.mem_cons_of_mem _ hmem,hlt,?_⟩
  intro j hj hj'
  rcases List.mem_cons.mp hj with rfl|hj
  · exact le_rfl
  exact hmax j hj hj'

theorem child (hs : SInvX N) (hl : i < N.length) (he : col N i = (d,1,0)) :
    Seat N i (d+1) (i+1) := by
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj'; omega,?_,
    .inr ⟨e1_of_col he,h.parent_one hs hl he⟩⟩
  intro j hj
  have hp := h.parent (e0_of_col he)
  cases hj with
  | refl => exact e2_of_col he
  | step hh ha => rw [hp] at hh; cases hh; exact h.clean _ ha

theorem plain (hs : SInvX N) (hl : i < N.length) (he : col N i = (d,1,0))
    (hn : i+1 < N.length → entry N 2 (i+1) = 0) : upg N i = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro j hj
  obtain ⟨_,_,_,hc,hh⟩ := upg_spec hj
  have hv := e2_of_col hc
  rcases hh with rfl|⟨ha,_⟩
  · rw [hn (upg_succ_lt hj)] at hv; omega
  rw [(h.child hs hl he).clean _ ha] at hv; omega

theorem advance (hl : j ≤ N.length) (hij : i ≤ j)
    (hh : ∀ k, i ≤ k → k < j → d ≤ entry N 0 k) : Seat N p d j := by
  refine ⟨h.prev.trans_le hij,hl,h.height,?_,h.clean,h.one⟩
  intro k hk hk'
  rcases lt_or_ge k i with h'|h'
  · exact h.after k hk h'
  exact hh k h' hk'
end Seat

theorem Seat.start (hs : SInvX N) (ha : Atomic P) (he : N.take P.length = P) :
    Seat N 0 1 P.length := by
  have hl := congrArg List.length he
  rw [List.length_take] at hl
  refine ⟨List.length_pos_iff.mpr ha.1,by omega,by rw [hs.e00],?_,?_,.inl rfl⟩
  · intro j hj hj'
    rw [← entry_take _ _ hj',he]; exact ha.2 _ hj hj'
  intro j hj
  have hz : j = 0 := by
    by_contra hn
    have := anc0_e0_lt hj hn
    rw [hs.e00] at this; omega
  rw [hz]; exact hs.r12 _ (hs.r01 _ hs.e00)

theorem Seat.append (h : Seat N p d A.length) (hw : Word d M x)
    (he : N.take (A ++ M).length = A ++ M) : Seat N p d (A++M).length := by
  have hl := congrArg List.length he
  rw [List.length_take] at hl
  apply h.advance (by omega) (by simp)
  intro j hj hj'
  rw [← entry_take _ _ hj',he]; exact hw.bound A hj hj'

theorem front (he : N.take (A++M).length = A++M) : N.take A.length = A := by
  have hh := congrArg (List.take A.length) he
  simpa [List.take_take] using hh

theorem Hole.seat (h : Hole P b A d F) (hs : SInvX N) (ha : Atomic P)
    (he : N.take A.length = A) : ∃ p, Seat N p d A.length := by
  induction h with
  | root hw => exact ⟨0,(Seat.start hs ha (front he)).append hw.word he⟩
  | @child A d F L a h hw ih =>
    obtain ⟨p,hp⟩ := ih (front he)
    have hl := congrArg List.length he
    simp only [List.length_take,List.length_append,List.length_cons] at hl
    have hc : col N A.length = (d,1,0) := by
      rw [← col_take _ (by simp : A.length < (A ++ (d,1,0)::L).length),he]
      exact Blocks.col_right _ ((d,1,0)::L) 0
    have hh := hp.child hs (by omega) hc
    have hx : Seat N A.length (d+1) (A ++ [(d,1,0)]).length := by simpa
    rw [← List.singleton_append,← List.append_assoc] at he ⊢
    exact ⟨_,hx.append hw.word he⟩

#print axioms focus
#print axioms Hole.seat
end Ytosk.Inverse.Woods

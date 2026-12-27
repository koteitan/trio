import Inverse.Levels
/-! # Locating the active summand and its ancestors -/
namespace Ytosk.Inverse.Levels
open T Forest Graft
open Stack (Tree)
open Groups (liftBy lift_length)
variable {P A B M N L R : Mat} {x y u b : T} {d i j p : Nat} {F : T → T}

def Focus (P : Mat) (b : T) (N : Mat) (v : T) :=
  ∃ A d F, Hole P b A d F ∧
    ((∃ r, N = A ++ [(d,r+1,0)] ∧ v = F (Om (idx r))) ∨
      ∃ M x, Tree M x ∧ M ≠ [] ∧ N = A ++ liftBy d M ∧ v = F x)

theorem focus_one {r : Nat} {A M : Mat} {d : Nat} {F : T → T} {x : T} (h : Hole P b A d F) (hw : Word (d+1) M x) :
    Focus P b (A ++ (d,r+1,0)::M) (F (node r x)) := by
  induction M using (measure List.length).wf.induction generalizing A d F x r with
  | h M ih =>
    rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
    · exact ⟨_,_,_,h.child (r := r) hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
    cases hf with
    | nil => exact ⟨_,_,_,h,.inl ⟨r,rfl,rfl⟩⟩
    | @snoc s _ L R u v hl hr =>
      simpa using ih (r := s) R (by change R.length < (L ++ (d+1,s+1,0)::R).length; simp; omega) (h.child (r := r) hl) hr

theorem focus (h : Represents P b N x) : N = P ∧ x = psi z b z ∨ Focus P b N x := by
  obtain ⟨M,y,hw,rfl,rfl⟩ := h
  rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
  · exact .inr ⟨_,_,_,.root hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
  cases hf with
  | nil => exact .inl (by simp)
  | @snoc r _ _ _ _ _ hl hr =>
    right; simpa using focus_one (r := r) (Hole.root (P := P) (b := b) hl) hr

theorem lift_entry (d : Nat) (hi : i < M.length) : entry (liftBy d M) 0 i = entry M 0 i+d := by
  rw [Groups.lift_shift]
  simp [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hi]

theorem Word.lower (h : Word d M x) (hi : i < M.length) : d ≤ entry M 0 i := by
  induction h generalizing i with
  | ground ht =>
    rw [lift_length] at hi
    rw [lift_entry _ hi]; omega
  | @cons r d L R a b _ _ ih ih' =>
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
  zero : ∀ j, Anc0 N j p → entry N 1 j = 0 → j = 0

namespace Seat
variable (h : Seat N p d i)
include h

theorem parent (he : entry N 0 i = d) : par N 0 i = some p := by
  rw [par0_spec,he,← h.height]
  exact ⟨h.prev,by omega,fun j hj hj' => h.height.symm ▸ h.after _ hj hj'⟩

theorem parent_one (hs : SInvX N) (_hl : i < N.length) (he : col N i = (d,1,0)) :
    par N 1 i = some 0 := by
  obtain ⟨q,hq⟩ := par1_exists hs.e00 hs.r01 (by rw [e1_of_col he]; decide : 0 < entry N 1 i)
  have he' := pred_level hs hq
  rw [e1_of_col he] at he'
  have ha := anc0_of_par N 1 q i hq
  have hi := par_lt _ _ _ _ hq
  have hp := h.parent (e0_of_col he)
  cases ha with
  | refl => omega
  | step hh ha => rw [hp] at hh; cases hh; rwa [h.zero _ ha (by omega)] at hq

variable {r : Nat}

theorem child (_hs : SInvX N) (hl : i < N.length) (he : col N i = (d,r+1,0)) :
    Seat N i (d+1) (i+1) := by
  have hp := h.parent (e0_of_col he)
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj'; omega,?_,?_⟩
  · intro j hj
    cases hj with
    | refl => exact e2_of_col he
    | step hh ha => rw [hp] at hh; cases hh; exact h.clean _ ha
  intro j hj hz
  cases hj with
  | refl => rw [e1_of_col he] at hz; omega
  | step hh ha => rw [hp] at hh; cases hh; exact h.zero _ ha hz

theorem plain (hs : SInvX N) (hl : i < N.length) (he : col N i = (d,r+1,0))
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
  refine ⟨h.prev.trans_le hij,hl,h.height,?_,h.clean,h.zero⟩
  intro k hk hk'
  rcases lt_or_ge k i with h'|h'
  · exact h.after k hk h'
  exact hh k h' hk'
end Seat

theorem Seat.start (hs : SInvX N) (ha : Atomic P) (he : N.take P.length = P) :
    Seat N 0 1 P.length := by
  have hl := congrArg List.length he
  rw [List.length_take] at hl
  refine ⟨List.length_pos_iff.mpr ha.1,by omega,by rw [hs.e00],?_,?_,fun j hj _ => Nat.eq_zero_of_le_zero hj.le⟩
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
  | @child r A d F L a h hw ih =>
    obtain ⟨p,hp⟩ := ih (front he)
    have hl := congrArg List.length he
    simp only [List.length_take,List.length_append,List.length_cons] at hl
    have hc : col N A.length = (d,r+1,0) := by
      rw [← col_take _ (by simp : A.length < (A ++ (d,r+1,0)::L).length),he]
      exact Blocks.col_right _ ((d,r+1,0)::L) 0
    have hh := hp.child hs (by omega) hc
    have hx : Seat N A.length (d+1) (A ++ [(d,r+1,0)]).length := by simpa
    rw [← List.singleton_append,← List.append_assoc] at he ⊢
    exact ⟨_,hx.append hw.word he⟩

#print axioms focus
#print axioms Hole.seat
end Ytosk.Inverse.Levels

namespace Ytosk.Inverse.Levels
open T Forest Graft Groups
open Stack (Tree)
open Woods (Ground)
variable {P M N L R : Mat} {d i j p r : Nat} {x y : T} {ρ : Valn}
section
variable (h : Ground N P M d)
include h
theorem kids (ha : Seat N p (d+1) P.length) :
    (children N p).filter (fun j => decide (P.length ≤ j ∧ j < P.length+M.length)) =
      (roots M).map (P.length + ·) := by
  apply eq_of_sorted_mem _ _ ((children_sorted N p).filter _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  have hs := h.inv
  have ht := h.size
  have hh := ha.height
  have hp := ha.prev
  intro j
  rw [List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨hj,hl,hu⟩
    obtain ⟨_,hpar⟩ := mem_children_iff.mp hj
    obtain ⟨_,_,hb⟩ := (par0_spec _).mp hpar
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hj' : j < M.length := by omega
    have he : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have hv := hb (P.length+0) (by omega) (by omega)
      rw [h.at_row hj',h.at_row (by omega),hs.e00] at hv; omega
    exact ⟨j,mem_roots.mpr ⟨hj',by rw [col_eq_entries,he,hs.r01 j he,hs.r12 j (hs.r01 j he)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  refine ⟨mem_children_iff.mpr ⟨by omega,(par0_spec _).mpr ⟨by omega,?_,?_⟩⟩,by omega⟩
  · rw [h.at_row hl,e0_of_col he]; omega
  intro i hi hi'
  rw [h.at_row hl,e0_of_col he,Nat.zero_add]
  rcases lt_or_ge i P.length with h'|h'
  · exact ha.after i hi h'
  exact h.at_row_pos h' (by omega)

theorem terms (ha : Seat N p (d+1) P.length) (ht : Tree M x) (hc : Cons N ρ) :
    ((children N p).filter (fun j => decide (P.length ≤ j ∧ j < P.length+M.length))).map
      (cnt N ρ p) = summands x := by
  rw [kids h ha,← h.values ht hc,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj; exact Lift.clean (h.clean hj)


end
def FinitePath (N : Mat) (ρ : Valn) (p : Nat) :=
  ∀ q, Anc0 N q p → ρ.v q = natT (entry N 1 q)

theorem finite_child (ha : Seat N p d i) (hc : Cons N ρ) (hs : SInvX N)
    (hf : FinitePath N ρ p) (hi : i < N.length) (he : col N i = (d,r+1,0))
    (hu : upg N i = none) : FinitePath N ρ i := by
  have hp := ha.parent (e0_of_col he)
  have below {q} (ha : Anc0 N q i) (hl : q < i) : ρ.v q = natT (entry N 1 q) := by
    cases ha with
    | refl => omega
    | step hh ha => rw [hp] at hh; cases hh; exact hf _ ha
  intro q hq
  rcases hq.le.eq_or_lt with rfl|hlt
  · obtain ⟨k,hk⟩ := par1_exists hs.e00 hs.r01 (by rw [e1_of_col he]; omega : 0 < entry N 1 q)
    have hv := below (anc0_of_par N 1 k q hk) (par_lt _ _ _ _ hk)
    rw [(hc _ hi).2,vRhs,e2_of_col he,if_neg (by rw [e1_of_col he]; omega),if_pos rfl,
      hk,vOpt,hv,hu,pred_level hs hk]
    change sf (add _ one) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
  exact below hq hlt

theorem Word.head (h : Word d M x) (hm : M ≠ []) : entry M 0 0 = d ∧ entry M 2 0 = 0 := by
  cases h with
  | cons => exact ⟨rfl,rfl⟩
  | @ground _ M x ht =>
    have hl := List.length_pos_iff.mpr hm
    rw [lift_length] at hl
    have hi := Tower.inv ht
    refine ⟨by rw [lift_entry _ hl,hi.e00,Nat.zero_add],?_⟩
    rw [lift_shift]
    simpa [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hl] using hi.r12 0 (hi.r01 _ hi.e00)

structure Window (N : Mat) (d i : Nat) (M : Mat) : Prop where
  size : i + M.length ≤ N.length
  pre : N.take (i+M.length) = N.take i ++ M
  next : i+M.length < N.length → entry N 0 (i+M.length) < d ∧ entry N 2 (i+M.length) = 0

namespace Window
variable (h : Window N d i M)
include h

theorem col_at (hj : j < M.length) : col N (i+j) = col M j := by
  have := h.size
  rw [← col_take _ (by omega : i+j < i+M.length),h.pre]
  simpa [show i ≤ N.length by omega] using Blocks.col_right (N.take i) M j

theorem floor (hw : Word d M x) (hj : i ≤ j) (hl : j < i+M.length) : d ≤ entry N 0 j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [e0_of_col (h.col_at (by omega))]
  exact hw.lower (by omega)

theorem ground (hd : d = j+1) (hm : M = liftBy d P) (hi : 0 < i) (hp : SInvX P) :
    Ground N (N.take i) P j := by
  subst d M
  have hl := h.size
  rw [lift_length] at hl
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  refine ⟨by rw [hh]; exact hl,?_,by rw [hh]; exact hi,hp,?_⟩
  · have he := h.pre
    rw [lift_length] at he
    rw [hh,he,slice_shift,lift_shift]
  rw [hh]
  intro hx
  have he := h.next
  rw [lift_length] at he
  exact Nat.le_of_lt_succ (he hx).1

omit h in
theorem cons (h : Window N d i ((d,r+1,0)::(L++R))) (hr : Word d R y) :
    col N i = (d,r+1,0) ∧ Window N (d+1) (i+1) L ∧ Window N d (i+1+L.length) R := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,List.length_append,
    show i+(L.length+R.length+1) = i+1+L.length+R.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,r+1,0)] := by
    have hx := front (A := N.take i ++ [(d,r+1,0)]) (M := L++R) (N := N)
      (by rw [List.length_append,List.length_append,hh,List.length_singleton,List.length_append,
        ← Nat.add_assoc,he]; simp)
    simpa only [List.length_append,hh,List.length_singleton] using hx
  have h2 : N.take (i+1+L.length) = N.take (i+1) ++ L := by
    have hx := front (A := N.take (i+1) ++ L) (M := R) (N := N)
      (by rw [List.length_append,List.length_append,List.length_take,min_eq_left (by omega),
        he,h1]; simp)
    simpa only [List.length_append,List.length_take,min_eq_left (by omega : i+1 ≤ N.length)] using hx
  have ht : Window N d (i+1+L.length) R :=
    ⟨hl,by rw [he,h2,h1]; simp,hn⟩
  refine ⟨h.col_at (by simp : 0 < ((d,r+1,0)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
  intro hx
  by_cases hz : R = []
  · subst R; simp only [List.length_nil,Nat.add_zero] at hn
    exact ⟨(hn hx).1.trans (by omega),(hn hx).2⟩
  have hh := hr.head hz
  have hc := ht.col_at (List.length_pos_iff.mpr hz)
  rw [Nat.add_zero] at hc
  rw [e0_of_col hc,e2_of_col hc]
  exact ⟨hh.1.trans_lt (by omega),hh.2⟩
end Window


open Woods (list mem sorted front)
theorem Window.children_all (h : Window N d i M)
    (hs : Seat N p d i) (hi : p+1 = i) :
    children N p = list N p i (i+M.length) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (sorted ..)
  intro j
  rw [mem,mem_children_iff]
  refine ⟨fun hj => ⟨hj,by have := par_lt _ _ _ _ hj.2; omega,?_⟩,And.left⟩
  by_contra! he
  have hh := (h.next (he.trans_lt hj.1)).1
  obtain ⟨_,hl,hp⟩ := (par0_spec _).mp hj.2
  have := hs.height
  rcases he.eq_or_lt with rfl|he
  · omega
  have := hp _ (by omega : p < i+M.length) he
  omega

theorem list_cons (h : Window N d i ((d,r+1,0)::(L++R))) (hl : Word (d+1) L x)
    (hr : Word d R y) (hs : SInvX N) (ha : Seat N p d i) :
    list N p i (i+((d,r+1,0)::(L++R)).length) =
      i :: list N p (i+1+L.length) (i+1+L.length+R.length) := by
  obtain ⟨he,h1,_⟩ := h.cons hr
  have ht := h.size
  simp only [List.length_cons,List.length_append] at *
  apply eq_of_sorted_mem _ _ (sorted ..)
  · exact List.pairwise_cons.mpr ⟨fun j hj => by have := (mem.mp hj).2.1; omega,sorted ..⟩
  intro j
  rw [List.mem_cons,mem,mem]
  constructor
  · rintro ⟨⟨hj,hp⟩,hh,hj'⟩
    rcases hh.eq_or_lt with rfl|hh
    · exact .inl rfl
    have hx : i+1+L.length ≤ j := by
      by_contra! ht
      have := h1.floor hl hh ht
      have := hs.r0p _ _ hp
      have := ha.height
      omega
    exact .inr ⟨⟨hj,hp⟩,hx,by omega⟩
  rintro (rfl|⟨hj',hh,hj⟩)
  · exact ⟨⟨by omega,ha.parent (e0_of_col he)⟩,le_rfl,by omega⟩
  exact ⟨hj',by omega,by omega⟩

theorem Window.next_clean (h : Window N d i M) (hw : Word d M x) (hi : i < N.length) :
    entry N 2 i = 0 := by
  by_cases hm : M = []
  · subst M; exact (h.next hi).2
  exact (e2_of_col (h.col_at (List.length_pos_iff.mpr hm))).trans (hw.head hm).2

theorem Window.tail_seat (h : Window N d i ((d,r+1,0)::(L++R))) (hl : Word (d+1) L x)
    (hr : Word d R y) (ha : Seat N p d i) : Seat N p d (i+1+L.length) := by
  obtain ⟨he,h1,_⟩ := h.cons hr
  apply ha.advance h1.size (by omega)
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hh
  · exact (e0_of_col he).symm.le
  exact Nat.le_of_lt (h1.floor hl hh hj')


theorem read (hw : Word d M x) (h : Window N d i M) (ha : Seat N p d i)
    (hs : SInvX N) (hc : Cons N ρ) (hf : FinitePath N ρ p) (ho : isOT x = true) :
    (list N p i (i+M.length)).map (cnt N ρ p) = summands x ∧
    ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k := by
  induction hw generalizing i p with
  | @ground d M x ht =>
    have hd := ha.height
    have hi := ha.prev
    cases d with
    | zero => omega
    | succ d =>
      have hg := h.ground rfl rfl (by omega) (Tower.inv ht)
      have he : (N.take i).length = i := by simp [ha.size]
      rw [lift_length]
      constructor
      · have hu := terms hg (p := p) (by rw [he]; exact ha) ht hc
        rw [he] at hu; exact hu
      intro j k hj hl hu
      have hh := (hg.source (by rw [he]; exact hj) (by rw [he]; exact hl) hu).1
      rwa [he] at hh
  | @cons r d L R a b hl hr ihl ihr =>
    have ht := h.size
    simp only [List.length_cons,List.length_append] at ht
    obtain ⟨he,h₁,h₂⟩ := h.cons hr
    have hi : i < N.length := by omega
    have hp := ha.child hs hi he
    have hu := ha.plain hs hi he (h₁.next_clean hl)
    have hpv := finite_child ha hc hs hf hi he hu
    obtain ⟨hl',hl''⟩ := ihl h₁ hp hpv (isOT_arg ho)
    obtain ⟨hr',hr''⟩ := ihr h₂ (h.tail_seat hl hr ha) hf (isOT_rest ho)
    constructor
    · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
      have hh : sumN (summands a) = a := by
        simpa [sumN_nil] using Graft.fold (l := []) (t := a) (by simpa [sumN_nil] using isOT_arg ho)
      rw [list_cons h hl hr hs ha,List.map_cons,hr',Lift.clean (e2_of_col he),(hc _ hi).1,
        oRhs,hv,h₁.children_all hp rfl,hl',hh,sf_ot (isOT_head ho)]; rfl
    intro j k hj hj' hu'
    simp only [List.length_cons,List.length_append] at hj'
    rcases hj.eq_or_lt with rfl|hj
    · rw [hu] at hu'; contradiction
    rcases lt_or_ge j (i+1+L.length) with hh|hh
    · exact Nat.le_of_lt (hl'' _ _ hj hh hu')
    have := hr'' _ _ hh (by omega) hu'
    omega


#print axioms read
end Ytosk.Inverse.Levels

/-! # The value at the root of a forest of terms with positive finite indices -/
namespace Ytosk.Inverse.Levels
open T Relation Forest Graft
open Stack (Tree Roots)
open Principal (standard)
variable {P M N : Mat} {x y b : T}

open Woods (split_children list)
theorem protect (ha : Atomic P) (h : Word 1 M x) (hs : SInvX (P++M))
    (hm : M ≠ []) (hh : Groups.Protected (P++M) P.length) : Boundary (P++M) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  have ht : col (P++M) P.length = col M 0 := Blocks.col_right _ _ 0
  have he := h.head hm
  have h0 := (e0_of_col ht).trans he.1
  refine ⟨hp,by simp,previous hp h0 ((e2_of_col ht).trans he.2),hh,?_⟩
  intro j i hj hl hq
  by_cases hi : i = 0
  · exact .inl hi
  right
  by_contra! h'
  have ht' : 0 < entry (P++M) 0 i := (h.atomic ha).2 i (Nat.pos_of_ne_zero hi)
    ((h'.trans_le hj).trans hl)
  have h1 := hs.r0p _ _ hq
  rcases hj.eq_or_lt with rfl|hj
  · omega
  have := ((par0_spec _).mp hq).2.2 P.length h' hj; omega

theorem raw (s : Graft.Seed P b) (he : Snoc.arg P = b) (hw : Word 1 M x)
    (hs : standard (P++M)) (ho : isOT (psi z (app b x) z) = true) :
    Snoc.arg (P++M) = app b x := by
  by_cases hm : M = []
  · subst M
    have hz : x = z := by
      generalize hh : ([] : Mat) = R at hw
      cases hw with
      | ground ht =>
        have he' := congrArg List.length hh
        rw [Groups.lift_length,List.length_nil] at he'
        rw [← ht.eval,List.length_eq_zero_iff.mp he'.symm]; rfl
      | cons => contradiction
    rw [List.append_nil,hz,app_z_right,he]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M :=
    ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := read hw hv ha hi (consistent hs.1 hs.2) hf (isOT_app_right (isOT_arg ho))
  have hb := protect s.atomic hw hi hm (by simpa [Groups.Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hy : isOT (app (sumN (Graft.terms P)) x) = true := by
    change isOT (app (Snoc.arg P) x) = true
    rw [he]; exact isOT_arg ho
  unfold Snoc.arg
  rw [split_children,List.map_append,hsuf,hh,fold hy,← he]; rfl

theorem denotation (s : Graft.Seed P b) (he : Snoc.arg P = b) (hr : Represents P b N y)
    (hs : standard N) (ho : isOT y = true) : Roots N y ∧ Snoc.arg N = (match y with
      | psi _ a _ => a | z => z) := by
  obtain ⟨M,x,hw,rfl,rfl⟩ := hr
  have hv := raw s he hw hs ho
  have ha := hw.atomic s.atomic
  refine ⟨?_,hv⟩
  have ht := Snoc.root_formula ha hs.1 hs.2 (by rw [hv]; exact isOT_arg ho)
  have hb := s.normal
  rw [he] at hb
  rw [hv,spArg_app,hb,← sp_eq_spArg,sp_fold _ _ ho] at ht
  rw [← ht]
  exact atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [ht]; exact ho)

#print axioms denotation
end Ytosk.Inverse.Levels

import Inverse.Ground

/-! # Reading a nested forest in its ambient matrix -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree)
variable {P M N L R : Mat} {d i j p : Nat} {x y : T} {ρ : Valn}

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
theorem cons (h : Window N d i ((d,1,0)::(L++R))) (hr : Word d R y) :
    col N i = (d,1,0) ∧ Window N (d+1) (i+1) L ∧ Window N d (i+1+L.length) R := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,List.length_append,
    show i+(L.length+R.length+1) = i+1+L.length+R.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,1,0)] := by
    have hx := front (A := N.take i ++ [(d,1,0)]) (M := L++R) (N := N)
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
  refine ⟨h.col_at (by simp : 0 < ((d,1,0)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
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


def list (N : Mat) (p i j : Nat) := (children N p).filter (fun k => decide (i ≤ k ∧ k < j))

theorem mem : j ∈ list N p i d ↔
    (j < N.length ∧ par N 0 j = some p) ∧ (i ≤ j ∧ j < d) := by
  simp only [list,List.mem_filter,mem_children_iff,decide_eq_true_eq]

theorem sorted (N : Mat) (p i j : Nat) : (list N p i j).Pairwise (· < ·) :=
  (children_sorted N p).filter _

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

theorem list_cons (h : Window N d i ((d,1,0)::(L++R))) (hl : Word (d+1) L x)
    (hr : Word d R y) (hs : SInvX N) (ha : Seat N p d i) :
    list N p i (i+((d,1,0)::(L++R)).length) =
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

theorem Window.tail_seat (h : Window N d i ((d,1,0)::(L++R))) (hl : Word (d+1) L x)
    (hr : Word d R y) (ha : Seat N p d i) : Seat N p d (i+1+L.length) := by
  obtain ⟨he,h1,_⟩ := h.cons hr
  apply ha.advance h1.size (by omega)
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hh
  · exact (e0_of_col he).symm.le
  exact Nat.le_of_lt (h1.floor hl hh hj')


theorem read (hw : Word d M x) (h : Window N d i M) (ha : Seat N p d i)
    (hs : SInvX N) (hc : Cons N ρ) (ho : isOT x = true) :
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
      · have hu := hg.terms (p := p) (by rw [he]; exact ha) ht hc
        rw [he] at hu; exact hu
      intro j k hj hl hu
      have hh := (hg.source (by rw [he]; exact hj) (by rw [he]; exact hl) hu).1
      rwa [he] at hh
  | @cons d L R a b hl hr ihl ihr =>
    have ht := h.size
    simp only [List.length_cons,List.length_append] at ht
    obtain ⟨he,h₁,h₂⟩ := h.cons hr
    have hi : i < N.length := by omega
    have hp := ha.child hs hi he
    have hu := ha.plain hs hi he (h₁.next_clean hl)
    obtain ⟨hl',hl''⟩ := ihl h₁ hp (isOT_arg ho)
    obtain ⟨hr',hr''⟩ := ihr h₂ (h.tail_seat hl hr ha) (isOT_rest ho)
    constructor
    · have h0 : ρ.v 0 = z := by
        rw [(hc _ (by omega : 0 < N.length)).2,vRhs,if_pos (hs.r01 _ hs.e00)]
      have hv : ρ.v i = one := by
        rw [(hc _ hi).2,vRhs,e1_of_col he,e2_of_col he,if_neg (by decide),if_pos rfl,
          ha.parent_one hs hi he,vOpt,h0,hu]; rfl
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
end Ytosk.Inverse.Woods

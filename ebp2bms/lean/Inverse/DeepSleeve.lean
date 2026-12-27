import Inverse.DeepShield

/-! # Plain columns under any enclosing marker -/
namespace Ytosk.Inverse.Deep
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat}

def Small (d m : Nat) (M : Mat) := ∀ j, j < M.length → entry M 0 j = d →
  entry M 1 j < m ∧ entry M 2 j = 0

structure Slice (N : Mat) (D : Set Nat) (d i : Nat) (M : Mat) : Prop where
  size : i + M.length ≤ N.length
  pre : N.take (i+M.length) = N.take i ++ M
  next : i+M.length < N.length → entry N 0 (i+M.length) < d ∧ Outside N D (i+M.length)

namespace Slice
variable (h : Slice N D d i M)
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
    rw [hh,he,Groups.slice_shift,lift_shift]
  rw [hh]
  intro hx
  have he := h.next
  rw [lift_length] at he
  exact Nat.le_of_lt_succ (he hx).1

end Slice

theorem Slice.children_all (h : Slice N D d i M)
    (hs : Place N D p d i) (hi : p+1 = i) :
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

theorem floor (h : Slice N D d i M) (hw : Floor d M) (hj : i ≤ j) (hl : j < i+M.length) : d ≤ entry N 0 j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [e0_of_col (h.col_at (by omega))]
  exact hw (by omega)


variable {q : Nat}
theorem split_window (h : Slice N D d i ((d,r+1,q)::(L++R))) (hr : Layout d R) :
    col N i = (d,r+1,q) ∧ Slice N D (d+1) (i+1) L ∧ Slice N D d (i+1+L.length) R := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,List.length_append,
    show i+(L.length+R.length+1) = i+1+L.length+R.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,r+1,q)] := by
    have hx := front (A := N.take i ++ [(d,r+1,q)]) (M := L++R) (N := N)
      (by rw [List.length_append,List.length_append,hh,List.length_singleton,List.length_append,
        ← Nat.add_assoc,he]; simp)
    simpa only [List.length_append,hh,List.length_singleton] using hx
  have h2 : N.take (i+1+L.length) = N.take (i+1) ++ L := by
    have hx := front (A := N.take (i+1) ++ L) (M := R) (N := N)
      (by rw [List.length_append,List.length_append,List.length_take,min_eq_left (by omega),
        he,h1]; simp)
    simpa only [List.length_append,List.length_take,min_eq_left (by omega : i+1 ≤ N.length)] using hx
  have ht : Slice N D d (i+1+L.length) R :=
    ⟨hl,by rw [he,h2,h1]; simp,hn⟩
  refine ⟨h.col_at (by simp : 0 < ((d,r+1,q)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
  intro hx
  by_cases hz : R = []
  · subst R; simp only [List.length_nil,Nat.add_zero] at hn
    exact ⟨(hn hx).1.trans (by omega),(hn hx).2⟩
  have hh := hr.head hz
  have hc := ht.col_at (List.length_pos_iff.mpr hz)
  rw [Nat.add_zero] at hc
  rw [e0_of_col hc]
  exact ⟨hh.1.trans_lt (by omega),.inl ((e2_of_col hc).trans hh.2)⟩
theorem list_cons (h : Slice N D d i ((d,r+1,q)::(L++R))) (hl : Floor (d+1) L)
    (hr : Layout d R) (hs : SInvX N) (ha : Place N D p d i) :
    list N p i (i+((d,r+1,q)::(L++R)).length) =
      i :: list N p (i+1+L.length) (i+1+L.length+R.length) := by
  obtain ⟨he,h1,_⟩ := split_window h hr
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
      have := floor h1 hl hh ht
      have := hs.r0p _ _ hp
      have := ha.height
      omega
    exact .inr ⟨⟨hj,hp⟩,hx,by omega⟩
  rintro (rfl|⟨hj',hh,hj⟩)
  · exact ⟨⟨by omega,ha.parent (e0_of_col he)⟩,le_rfl,by omega⟩
  exact ⟨hj',by omega,by omega⟩

theorem tail_seat (h : Slice N D d i ((d,r+1,q)::(L++R))) (hl : Floor (d+1) L)
    (hr : Layout d R) (ha : Place N D p d i) : Place N D p d (i+1+L.length) := by
  obtain ⟨he,h1,_⟩ := split_window h hr
  apply ha.advance h1.size (by omega)
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hh
  · exact (e0_of_col he).symm.le
  exact Nat.le_of_lt (floor h1 hl hh hj')


section
variable (h : Ground N P M d)
include h
theorem kids (ha : Place N D p (d+1) P.length) :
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

theorem terms (ha : Place N D p (d+1) P.length) (ht : Tree M x) (hc : Cons N ρ) :
    ((children N p).filter (fun j => decide (P.length ≤ j ∧ j < P.length+M.length))).map
      (cnt N ρ p) = summands x := by
  rw [kids h ha,← h.values ht hc,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj; exact Lift.clean (h.clean hj)


end
structure Reading (d : Nat) (M : Mat) (x : T) : Prop where
  shape : Layout d M
  ot : isOT x = true
  read : ∀ {D : Set Nat} {N : Mat} {i p : Nat} {ρ : Valn}, Slice N D d i M → Place N D p d i →
    SInvX N → Cons N ρ → Values N ρ p → Open N p ∨ Small d (entry N 1 p) M →
    (list N p i (i+M.length)).map (cnt N ρ p) = summands x ∧
    ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k ∧ k < i+M.length


theorem Reading.simple (h : Reading d M x) : Badge.Reading d M x := by
  refine ⟨h.shape,h.ot,?_⟩
  intro N i p ρ hw hp hs hc hf
  have ht : Slice N ∅ d i M := ⟨hw.size,hw.pre,fun hl => ⟨(hw.next hl).1,.inl (hw.next hl).2⟩⟩
  have hh : Place N ∅ p d i := ⟨hp.prev,hp.size,hp.height,hp.after,
    fun j hj => .inl (hp.clean j hj),by simp⟩
  obtain ⟨hv,hu⟩ := h.read ht hh hs hc (fun j hj _ => hf j hj) (.inl (hp.clean p (.refl _)))
  exact ⟨hv,fun j k hj hl he => (hu j k hj hl he).1⟩

theorem ground (ht : Tree M x) (d : Nat) : Reading d (liftBy d M) x := by
  refine ⟨Badge.layout (.ground ht),ht.data.2.2.ot,?_⟩
  intro D N i p ρ h ha hs hc hf _
  have hd := ha.height
  have hi := ha.prev
  cases d with
  | zero => omega
  | succ d =>
    have hg := h.ground rfl rfl (by omega) (Tower.inv ht)
    have he : (N.take i).length = i := by simp [ha.size]
    rw [lift_length]
    constructor
    · have hu := terms hg (D := D) (p := p) (by rw [he]; exact ha) ht hc
      rw [he] at hu; exact hu
    intro j k hj hl hu
    have hh := (hg.source (by rw [he]; exact hj) (by rw [he]; exact hl) hu).1
    rw [he] at hh
    refine ⟨hh,?_⟩
    rcases (Classical.choose_spec (upg_spec hu)).2.2.2 with rfl|⟨_,hh⟩
    · by_contra! hl'
      have hv := hg.prev (by omega)
      rw [he,show i+M.length-1 = j by omega,hu] at hv
      contradiction
    omega

theorem restrict (h : Open N p ∨ Small d (entry N 1 p) ((d,r+1,q)::(L++R))) :
    (Open N p ∨ r+1 < entry N 1 p) ∧ (Open N p ∨ Small d (entry N 1 p) R) := by
  rcases h with h|h
  · exact ⟨.inl h,.inl h⟩
  have he : r+1 < entry N 1 p := (h 0 (by simp) rfl).1
  refine ⟨.inr (by omega),.inr ?_⟩
  intro j hj hh
  have hc : col ((d,r+1,q)::(L++R)) (L.length+j+1) = col R j := Blocks.col_right _ _ _
  have ht := h (L.length+j+1) (by simp;omega) ((e0_of_col hc).trans hh)
  rwa [e1_of_col hc,e2_of_col hc] at ht

theorem plain_cons (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (he' : sf (Levels.node r a) = Levels.node r c)
    (ho : isOT (app (Levels.node r c) b) = true) :
    Reading d ((d,r+1,0)::(L++R)) (app (Levels.node r c) b) := by
  have hl := hl'.shape
  have hr := hr'.shape
  refine ⟨Badge.block_layout r hl.lower hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hu := ha.no_up he hx (by
    intro h'
    left
    by_cases hm : L = []
    · subst L; exact (h₁.next h').2
    exact .inl ((e2_of_col (h₁.col_at (List.length_pos_iff.mpr hm))).trans (hl.head hm).2))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Open N i := e2_of_col he
  obtain ⟨ul,vl⟩ := hl'.read h₁ hp hs hc hpv (.inl hg)
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl.lower hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    unfold Levels.node at he'
    rw [list_cons h hl.lower hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,Mountain.total hl'.ot,he']; rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+L.length) with hh|hh
  · have := vl _ _ hj hh hu';omega
  have := vr _ _ hh (by omega) hu'
  omega

#print axioms plain_cons
end Ytosk.Inverse.Deep

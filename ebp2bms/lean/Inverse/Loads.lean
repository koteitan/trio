import Inverse.Tags
/-! # Reading a marker carrying a shifted countable forest -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
abbrev Cargo := List (Mat × T)
variable {L S : Cargo}

def upper (x : T) := psi wT x z
def box (d r : Nat) (M : Mat) := (d,r+1,1)::liftBy (d+1) M
def row (d r : Nat) (L : Cargo) := L.flatMap fun q => box d r q.1
def weight : Cargo → T
  | [] => z
  | (_,x)::L => app (upper x) (weight L)

theorem row_cons (d r : Nat) (M : Mat) (x : T) (L : Cargo) :
    row d r ((M,x)::L) = box d r M ++ row d r L := rfl

theorem weight_app (L S : Cargo) : weight (L++S) = app (weight L) (weight S) := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [weight,ih,app_assoc]

theorem row_app (d r : Nat) (L S : Cargo) : row d r (L++S) = row d r L ++ row d r S := by
  simp [row]

theorem weight_snoc (L : Cargo) (M : Mat) (x : T) :
    weight (L++[(M,x)]) = app (weight L) (upper x) := by simp [weight_app,weight]

theorem row_snoc (d r : Nat) (L : Cargo) (M : Mat) (x : T) :
    row d r (L++[(M,x)]) = row d r L ++ box d r M := by simp [row]

theorem total {t : T} (h : isOT t = true) : sumN (summands t) = t := by
  simpa [sumN_nil] using Graft.fold (l := []) (t := t) (by simpa [sumN_nil] using h)

theorem child_list (h : Ground N (N.take (i+1)) M d) (hi : i < N.length)
    (he : entry N 0 i = d) : children N i = (roots M).map (i+1 + ·) := by
  have ht := h.size
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  rw [hl] at ht
  have hv {j : Nat} (hj : j < M.length) : entry N 0 (i+1+j) = entry M 0 j + (d+1) := by
    simpa only [hl] using h.at_row hj
  have hs := h.inv
  apply eq_of_sorted_mem _ _ (children_sorted ..)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  intro j
  rw [mem_children_iff,List.mem_map]
  constructor
  · rintro ⟨hj,hp⟩
    obtain ⟨hh,ha,hb⟩ := (par0_spec _).mp hp
    rw [he] at ha
    have hu : j < i+1+M.length := by
      by_contra! hu
      have hx := h.next (by omega)
      rw [hl] at hx
      rcases hu.eq_or_lt with rfl|hu
      · omega
      have := hb (i+1+M.length) (by omega) hu; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
    have hj' : j < M.length := by omega
    have hz : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have hx := hb (i+1+0) (by omega) (by omega)
      rw [hv hj',hv (by omega),hs.e00] at hx; omega
    exact ⟨j,mem_roots.mpr ⟨hj',by rw [col_eq_entries,hz,hs.r01 j hz,hs.r12 j (hs.r01 j hz)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hh,hj'⟩ := mem_roots.mp hj
  rw [par0_spec,he,hv hh,e0_of_col hj']
  refine ⟨by omega,by omega,by omega,?_⟩
  intro l hl' hl''
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl'
  rw [hv (by omega)]; omega

theorem no_bumps (h : Ground N (N.take (i+1)) M d) (hi : i < N.length)
    (he : entry N 0 i = d) (ht : Tree M x) (hc : Cons N ρ) :
    sumN (one :: (children N i).map (bumpTerm N ρ i)) = one ∧
    sumN ((children N i).map (cnt N ρ i)) = x := by
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hh : ∀ j ∈ children N i, entry N 2 j = 0 := by
    intro j hj
    rw [child_list h hi he] at hj
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hj
    simpa only [hl] using h.clean hl'
  constructor
  · have hu : ∀ t ∈ (children N i).map (bumpTerm N ρ i), t = z := by
      intro t hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      rw [bumpTerm,if_neg (fun he => by have := e2_of_col he;rw [hh j hj] at this;contradiction)]
    generalize (children N i).map (bumpTerm N ρ i) = l at hu ⊢
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [hu _ List.mem_cons_self]
      exact ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
  have hv := h.values ht hc
  rw [hl] at hv
  rw [List.map_congr_left (g := ρ.o) (fun j hj => Lift.clean (hh j hj)),child_list h hi he,hv]
  exact total ht.data.2.2.ot

def Clear (N : Mat) (p i : Nat) := ∀ k, i = k+1 → k = p ∨ upg N k = none

theorem loaded (h : Ground N (N.take (i+1)) M (d+1)) (hi : i < N.length)
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Seat N p (d+1) i)
    (ht : Tree M x) (hc : Cons N ρ) (hv : ρ.v p = natT r) (hprev : Clear N p i)
    (ho : isOT (upper x) = true) : cnt N ρ p i = upper x := by
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hu : isUpg N i ≠ true := by
    simp only [ne_eq,isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨k,hk,hu⟩
    obtain ⟨_,_,_,he',hh'⟩ := upg_spec hu
    rcases hh' with hh'|⟨ha,ht'⟩
    · rcases hprev _ hh' with rfl|hh
      · have := e1_of_col he'
        rw [e1_of_col hj,e1_of_col he] at this;omega
      rw [hh] at hu;contradiction
    have hx : k < (N.take (i+1)).length + M.length := by
      by_contra! hx
      have := h.next (by omega)
      have := anc0_e0_lt (anc_between ha _ (by omega : i ≤ (N.take (i+1)).length+M.length) hx)
        (by omega)
      rw [e0_of_col hj] at this; omega
    have := (h.source (by omega) hx hu).1;omega
  obtain ⟨hb,ha⟩ := no_bumps h hi (e0_of_col hj) ht hc
  obtain ⟨ho',hv'⟩ := hc _ hi
  rw [vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hb] at hv'
  have hw : ρ.v i = wT := by rw [hv'];cases r <;> rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (fun h => hu h.1),
    ho',oRhs,hw,ha];exact sf_ot ho

def Starts (d : Nat) (Q : Mat) := Q ≠ [] → entry Q 0 0 = d

theorem box_split (h : Window N d i (box d r M ++ Q)) (hq : Starts d Q)
    (ht : Tree M x) :
    col N i = (d,r+1,1) ∧ Ground N (N.take (i+1)) M d ∧ Window N d (i+1+M.length) Q := by
  change Window N d i ((d,r+1,1)::(liftBy (d+1) M ++ Q)) at h
  have he := h.col_at (by simp : 0 < ((d,r+1,1)::(liftBy (d+1) M ++ Q)).length)
  have hh := tail_tag h
  have hl := hh.size
  have hp := hh.pre
  have hn := hh.next
  rw [List.length_append,lift_length,← Nat.add_assoc] at hl hp hn
  have hi : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hw : N.take (i+1+M.length) = N.take (i+1) ++ liftBy (d+1) M := by
    have hx := front (A := N.take (i+1) ++ liftBy (d+1) M) (M := Q) (N := N)
      (by rw [List.length_append,List.length_append,hi,lift_length,hp,List.append_assoc])
    simpa only [List.length_append,hi,lift_length] using hx
  have hw' : Window N d (i+1+M.length) Q := ⟨hl,by rw [hw,hp,List.append_assoc],hn⟩
  refine ⟨he,⟨by rw [hi];omega,by rw [hi,hw,slice_shift,lift_shift],by omega,Tower.inv ht,?_⟩,hw'⟩
  rw [hi]
  intro hj
  by_cases hz : Q = []
  · subst Q;exact (hw'.next hj).1.le
  exact ((e0_of_col (hw'.col_at (List.length_pos_iff.mpr hz))).trans (hq hz)).le

theorem box_next (h : Window N d i (box d r M ++ Q)) (hq : Starts d Q)
    (ht : Tree M x) (hs : SInvX N) (hp : Seat N p d i) :
    Seat N p d (i+1+M.length) ∧ Clear N p (i+1+M.length) ∧
    list N p i (i+(box d r M ++ Q).length) = i :: list N p (i+1+M.length) (i+1+M.length+Q.length) := by
  obtain ⟨he,hg,hw⟩ := box_split h hq ht
  have hl := hw.size
  have hh : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hx (j : Nat) (hj : i+1 ≤ j) (hj' : j < i+1+M.length) : d < entry N 0 j :=
    hg.at_row_pos (by omega) (by omega)
  refine ⟨hp.advance (by omega) (by omega) ?_,?_,?_⟩
  · intro j hj hj'
    rcases hj.eq_or_lt with rfl|hj
    · exact (e0_of_col he).symm.le
    exact (hx _ hj hj').le
  · intro j hj;right
    by_cases hm : M = []
    · subst M
      obtain rfl : i = j := by simpa using hj
      rw [upg,if_pos (.inr (.inl (e2_of_col he)))]
    have := hg.prev (List.length_pos_iff.mpr hm)
    rwa [show (N.take (i+1)).length+M.length-1 = j by omega] at this
  rw [List.length_append,box,List.length_cons,lift_length]
  apply eq_of_sorted_mem _ _ (sorted ..)
  · exact List.pairwise_cons.mpr ⟨fun j hj => by have := (mem.mp hj).2.1;omega,sorted ..⟩
  intro j
  rw [List.mem_cons,mem,mem]
  constructor
  · rintro ⟨⟨hj,hp'⟩,ha,hb⟩
    rcases ha.eq_or_lt with rfl|ha
    · exact .inl rfl
    have hu : i+1+M.length ≤ j := by
      by_contra! hu
      have := hx j ha hu
      have := hs.r0p _ _ hp'
      have := hp.height
      omega
    exact .inr ⟨⟨hj,hp'⟩,hu,by omega⟩
  rintro (rfl|⟨hj',ha,hb⟩)
  · exact ⟨⟨by omega,hp.parent (e0_of_col he)⟩,le_rfl,by omega⟩
  exact ⟨hj',by omega,by omega⟩

theorem row_starts (h : Layout d Q) (r : Nat) (L : Cargo) : Starts d (row d r L ++ Q) := by
  cases L with
  | nil => exact fun hm => (h.head hm).1
  | cons => exact fun _ => rfl

theorem row_floor (h : Layout d Q) (r : Nat) (L : Cargo) : Floor d (row d r L ++ Q) := by
  induction L with
  | nil => exact h.lower
  | cons p L ih =>
    obtain ⟨M,x⟩ := p
    rw [row_cons,List.append_assoc,box,List.cons_append]
    rintro (_|i) hi
    · exact le_rfl
    have hl := Nat.lt_of_succ_lt_succ hi
    by_cases hm : i < (liftBy (d+1) M).length
    · rw [show entry ((d,r+1,1)::(liftBy (d+1) M ++ (row d r L ++ Q))) 0 (i+1) =
        entry (liftBy (d+1) M ++ (row d r L ++ Q)) 0 i by rfl,
        ← entry_take _ _ hm,List.take_left,lift_entry _ (by rwa [lift_length] at hm)];omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hm)
    rw [List.length_append] at hl
    exact (e0_of_col (Blocks.col_right (liftBy (d+1) M) (row d r L ++ Q) j)).symm ▸
      ih (i := j) (by omega)

theorem row_read (h : Reading (d+1) Q y) (hsound : Sound L) (ho : isOT (weight L) = true)
    (hw : Window N (d+1) i (row (d+1) r L ++ Q))
    (hp : Seat N p (d+1) i) (he : col N p = (d,r,0)) (hprev : Clear N p i)
    (hs : SInvX N) (hc : Cons N ρ) (hf : FinitePath N ρ p) :
    (list N p i (i+(row (d+1) r L ++ Q).length)).map (cnt N ρ p) =
      summands (app (weight L) y) ∧
    ∀ j k, i ≤ j → j < i+(row (d+1) r L ++ Q).length → upg N j = some k → i ≤ k := by
  induction L generalizing i with
  | nil => exact h.read hw hp hs hc hf
  | cons m L ih =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := hsound _ List.mem_cons_self
    rw [row_cons,List.append_assoc] at hw ⊢
    rw [weight] at ho ⊢
    have hq := row_starts h.shape r L
    obtain ⟨hj,hg,hw'⟩ := box_split hw hq ht
    obtain ⟨hp',hpv,hl⟩ := box_next hw hq ht hs hp
    obtain ⟨hu,hv⟩ := ih (fun _ hh => hsound _ (List.mem_cons_of_mem _ hh)) (isOT_app_right ho) hw' hp' hpv
    have hx := hp'.size
    rw [hl,List.map_cons,hu,loaded hg (by omega) he hj hp ht hc (by rw [hf _ (.refl _),e1_of_col he])
      hprev (isOT_app_left ho)]
    refine ⟨rfl,?_⟩
    intro j k hj' hh hu'
    rcases hj'.eq_or_lt with rfl|ht
    · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
    rw [List.length_append,box,List.length_cons,lift_length] at hh
    by_cases hb : i+1+M.length ≤ j
    · have := hv _ _ hb (by omega) hu';omega
    have ha : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
    have := (hg.source (by omega) (by omega) hu').1
    omega

#print axioms row_read
end Ytosk.Inverse.Mountain

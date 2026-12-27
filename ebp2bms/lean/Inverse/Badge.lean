import Inverse.RidgeGaps

/-! # Reading finite-index nodes with a row-two marker -/
namespace Ytosk.Inverse.Badge
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Woods (list mem sorted split_children)
variable {P A N M L R : Mat} {d r i j p n s : Nat} {x y a b c : T} {ρ : Valn}

structure Layout (d : Nat) (M : Mat) : Prop where
  lower : ∀ {i}, i < M.length → d ≤ entry M 0 i
  head : M ≠ [] → entry M 0 0 = d ∧ entry M 2 0 = 0

theorem layout (h : Word d M x) : Layout d M := ⟨fun hi => h.lower hi,h.head⟩

def Floor (d : Nat) (M : Mat) := ∀ {i}, i < M.length → d ≤ entry M 0 i

theorem marker_floor (h : Layout d L) : Floor d ((d,r+2,1)::L) := by
  intro i hi
  cases i with
  | zero => exact le_rfl
  | succ i => exact h.lower (i := i) (Nat.lt_of_succ_lt_succ hi)

theorem block_layout (r : Nat) (hl : Floor (d+1) L) (hr : Layout d R) :
    Layout d ((d,r+1,0)::(L++R)) := by
  refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
  intro i hi
  cases i with
  | zero => exact le_rfl
  | succ i =>
    simp only [List.length_cons,List.length_append] at hi
    change d ≤ entry (L ++ R) 0 i
    by_cases hh : i < L.length
    · rw [← entry_take _ _ hh,List.take_left]
      exact Nat.le_of_lt (hl hh)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
    rw [← show ix L i = L.length+i from rfl,ex0 (by omega : i < R.length)]; exact hr.lower (by omega)

theorem Layout.bound (h : Layout d M) (A : Mat) (hi : A.length ≤ i) (hh : i < (A++M).length) :
    d ≤ entry (A++M) 0 i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [List.length_append] at hh
  rw [← show ix A i = A.length+i from rfl,ex0 (by omega : i < M.length)]; exact h.lower (by omega)

theorem Layout.atomic (h : Layout 1 M) (ha : Atomic P) : Atomic (P ++ M) := by
  refine ⟨by simp [ha.1],?_⟩
  intro i hi hl
  rcases lt_or_ge i P.length with hp|hp
  · rw [← entry_take _ _ hp,List.take_left]; exact ha.2 i hi hp
  exact h.bound P hp hl

theorem floor (h : Window N d i M) (hw : Floor d M) (hj : i ≤ j) (hl : j < i+M.length) : d ≤ entry N 0 j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [e0_of_col (h.col_at (by omega))]
  exact hw (by omega)


variable {q : Nat}
theorem split_window (h : Window N d i ((d,r+1,q)::(L++R))) (hr : Layout d R) :
    col N i = (d,r+1,q) ∧ Window N (d+1) (i+1) L ∧ Window N d (i+1+L.length) R := by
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
  have ht : Window N d (i+1+L.length) R :=
    ⟨hl,by rw [he,h2,h1]; simp,hn⟩
  refine ⟨h.col_at (by simp : 0 < ((d,r+1,q)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
  intro hx
  by_cases hz : R = []
  · subst R; simp only [List.length_nil,Nat.add_zero] at hn
    exact ⟨(hn hx).1.trans (by omega),(hn hx).2⟩
  have hh := hr.head hz
  have hc := ht.col_at (List.length_pos_iff.mpr hz)
  rw [Nat.add_zero] at hc
  rw [e0_of_col hc,e2_of_col hc]
  exact ⟨hh.1.trans_lt (by omega),hh.2⟩
theorem list_cons (h : Window N d i ((d,r+1,q)::(L++R))) (hl : Floor (d+1) L)
    (hr : Layout d R) (hs : SInvX N) (ha : Seat N p d i) :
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

theorem next_clean (h : Window N d i M) (hw : Layout d M) (hi : i < N.length) :
    entry N 2 i = 0 := by
  by_cases hm : M = []
  · subst M; exact (h.next hi).2
  exact (e2_of_col (h.col_at (List.length_pos_iff.mpr hm))).trans (hw.head hm).2

theorem tail_seat (h : Window N d i ((d,r+1,q)::(L++R))) (hl : Floor (d+1) L)
    (hr : Layout d R) (ha : Seat N p d i) : Seat N p d (i+1+L.length) := by
  obtain ⟨he,h1,_⟩ := split_window h hr
  apply ha.advance h1.size (by omega)
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hh
  · exact (e0_of_col he).symm.le
  exact Nat.le_of_lt (floor h1 hl hh hj')


theorem protect (ha : Atomic P) (h : Layout 1 M) (hs : SInvX (P++M))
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

structure Reading (d : Nat) (M : Mat) (x : T) : Prop where
  shape : Layout d M
  ot : isOT x = true
  read : ∀ {N : Mat} {i p : Nat} {ρ : Valn}, Window N d i M → Seat N p d i →
    SInvX N → Cons N ρ → FinitePath N ρ p →
    (list N p i (i+M.length)).map (cnt N ρ p) = summands x ∧
    ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k

theorem Reading.roots (h : Reading 1 M x) (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hm : M ≠ []) (hs : standard (P ++ M)) (ht : isOT (psi z (app b x) z) = true) :
    Snoc.arg (P ++ M) = app b x ∧ Roots (P ++ M) (psi z (app b x) z) := by
  have hw := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic hw hi hm (by simpa [Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hx : isOT (app (sumN (Graft.terms P)) x) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [he]; exact isOT_arg ht
  have hv' : Snoc.arg (P ++ M) = app b x := by
    unfold Snoc.arg
    rw [split_children,List.map_append,hsuf,hh,← he]; exact fold hx
  refine ⟨hv',?_⟩
  have hat := hw.atomic s.atomic
  have hr := Snoc.root_formula hat hs.1 hs.2 (by rw [hv']; exact isOT_arg ht)
  have hn := s.normal
  rw [he] at hn
  rw [hv',spArg_app,hn,← sp_eq_spArg,sp_fold _ _ ht] at hr
  rw [← hr]
  exact Forest.atom (consistent hs.1 hs.2) hat hs.1 hs.2 (by rw [hr]; exact ht)

theorem Reading.cons (hl' : Records (d+1) L a) (hr' : Reading d R b)
    (he' : sf (Levels.node r a) = Levels.node r c)
    (ho : isOT (app (Levels.node r c) b) = true) :
    Reading d ((d,r+1,0)::(L++R)) (app (Levels.node r c) b) := by
  obtain ⟨_,hw⟩ := hl'.shape
  have hl := layout hw
  have hr := hr'.shape
  refine ⟨block_layout r hl.lower hr,ho,?_⟩
  intro N i p ρ h ha hs hc hf
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hs hi he
  have hu := ha.plain hs hi he (next_clean h₁ hl)
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨ul,vl⟩ := hl'.read h₁ hp hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl.lower hr ha) hs hc hf
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (summands a) = a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := a) (by simpa [sumN_nil] using hl'.ot)
    unfold Levels.node at he'
    rw [list_cons h hl.lower hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he']; rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+L.length) with hh|hh
  · exact Nat.le_of_lt (vl _ _ hj hh hu')
  have := vr _ _ hh (by omega) hu'
  omega


theorem mark_value (hi : i+1 < N.length) (he : col N i = (d,r+1,0))
    (hj : col N (i+1) = (d+1,r+2,1)) (hp : Seat N i (d+1) (i+1))
    (hn : i+2 < N.length → entry N 0 (i+2) ≤ d+1)
    (hc : Cons N ρ) (hv : ρ.v i = idx r) :
    cnt N ρ i (i+1) = Lift.W := by
  have hpar : par N 1 (i+1) = some i := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hh : children N (i+1) = [] := by
    apply children_eq_of (by simp)
    intro j; simp only [List.not_mem_nil,iff_false]
    rintro ⟨hl,hw⟩
    obtain ⟨hj',ha,hh⟩ := (par0_spec _).mp hw
    rw [e0_of_col hj] at ha
    have := hn (by omega)
    rcases show j = i+2 ∨ i+2 < j by omega with rfl|ht
    · omega
    have := hh (i+2) (by omega) ht;omega
  have hu : isUpg N (i+1) ≠ true := by
    simp only [ne_eq,isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨k,hk,hu⟩
    obtain ⟨_,_,_,he',hh'⟩ := upg_spec hu
    rcases hh' with hh'|⟨ha,hl⟩
    · obtain rfl : k = i := by omega
      have := e1_of_col he'
      rw [e1_of_col hj,e1_of_col he] at this;omega
    obtain ⟨q,hq,ha'⟩ := anc0_child ha hl.ne
    have hm : q ∈ children N (i+1) := mem_children_iff.mpr ⟨ha'.le.trans_lt hk,hq⟩
    rw [hh] at hm;contradiction
  obtain ⟨ho,hv'⟩ := hc _ hi
  rw [vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hh] at hv'
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (fun h => hu h.1),
    ho,oRhs,hv',hh];rfl

theorem Reading.marker (hl : Reading (d+1) L x) (h : Window N (d+1) (i+1) ((d+1,r+2,1)::L))
    (hp : Seat N i (d+1) (i+1)) (he : col N i = (d,r+1,0))
    (hs : SInvX N) (hc : Cons N ρ) (hf : FinitePath N ρ i) :
    (children N i).map (cnt N ρ i) = Lift.W :: summands x ∧
    ∀ j k, i+1 ≤ j → j < i+1+((d+1,r+2,1)::L).length → upg N j = some k → i+1 ≤ k := by
  have hw : Window N (d+1) (i+1) ((d+1,r+2,1)::([]++L)) := h
  obtain ⟨hj,h₁,h₂⟩ := split_window hw hl.shape
  have h0 : Floor (d+2) [] := fun h => by simp at h
  obtain ⟨hu,hv⟩ := hl.read h₂ (tail_seat hw h0 hl.shape hp) hs hc hf
  constructor
  · have := h₂.size
    simp only [List.length_nil,Nat.add_zero] at this
    rw [hw.children_all hp rfl,list_cons hw h0 hl.shape hs hp,List.map_cons,hu,
      mark_value (by omega) he hj hp (fun hh => Nat.le_of_lt_succ (h₁.next hh).1) hc
        (by rw [hf _ (.refl _),e1_of_col he];rfl)]
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rw [List.length_cons] at hh
  exact Nat.le_of_lt (hv _ _ ht (by simp;omega) hu')


def marked (r d : Nat) (L : Mat) : Mat := (d,r+1,0)::(d+1,r+2,1)::L

theorem Reading.mark (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ho : isOT (app (node r (app Lift.W a)) b) = true) :
    Reading d (marked r d L ++ R) (app (node r (app Lift.W a)) b) := by
  have hl : Floor (d+1) ((d+1,r+2,1)::L) := fun hi => marker_floor hl'.shape hi
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::(((d+1,r+2,1)::L)++R)) _
  refine ⟨block_layout r hl hr,ho,?_⟩
  intro N i p ρ h ha hs hc hf
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hs hi he
  have hj : col N (i+1) = (d+1,r+2,1) := h₁.col_at (by simp : 0 < ((d+1,r+2,1)::L).length)
  have hu : upg N i = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hq
    obtain ⟨_,_,_,he',hh⟩ := upg_spec hq
    rcases hh with rfl|⟨hh,_⟩
    · have := e1_of_col he'
      rw [e1_of_col hj,e1_of_col he] at this;omega
    have := e2_of_col he'
    rw [hp.clean _ hh] at this;omega
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨ul,vl⟩ := hl'.marker h₁ hp he hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl hr ha) hs hc hf
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (Lift.W :: summands a) = app Lift.W a := by
      exact Graft.fold (l := [Lift.W]) (t := a) (by
        rw [sumN_single (by decide : isOT Lift.W = true)]; exact isOT_arg ho)
    rw [list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,ul,hh,sf_ot (isOT_head ho)];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+(L.length+1)) with hh|hh
  · exact Nat.le_of_lt (vl _ _ hj hh hu')
  have := vr _ _ hh (by simp;omega) hu'
  omega

#print axioms Reading.mark
end Ytosk.Inverse.Badge

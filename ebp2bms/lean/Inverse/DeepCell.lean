import Inverse.DeepSleeve

/-! # A finite forest below a marker of arbitrary positive height -/
namespace Ytosk.Inverse.Deep
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat}

open Mountain (upper row box weight Cargo)
variable {S U : Cargo}

def Start (d r : Nat) (M : Mat) := M ≠ [] → entry M 0 0 = d ∧ (entry M 2 0 = 0 ∨ entry M 1 0 = r+2)

theorem row_start (h : Layout d Q) (r : Nat) (S : Cargo) : Start d r (row d (r+1) S ++ Q) := by
  cases S with
  | nil => exact fun hm => ⟨(h.head hm).1,.inl (h.head hm).2⟩
  | cons => exact fun _ => ⟨rfl,.inr rfl⟩

theorem split_marker (h : Slice N D d i ((d,r+2,1)::(L++R))) (hr : Start d r R) :
    col N i = (d,r+2,1) ∧ Slice N (insert i D) (d+1) (i+1) L ∧ Slice N D d (i+1+L.length) R := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,List.length_append,
    show i+(L.length+R.length+1) = i+1+L.length+R.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,r+2,1)] := by
    have hx := front (A := N.take i ++ [(d,r+2,1)]) (M := L++R) (N := N)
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
  refine ⟨h.col_at (by simp : 0 < ((d,r+2,1)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
  intro hx
  by_cases hz : R = []
  · subst R; simp only [List.length_nil,Nat.add_zero] at hn
    refine ⟨(hn hx).1.trans (by omega),?_⟩
    rcases (hn hx).2 with hh|⟨u,hu,hq⟩
    · exact .inl hh
    exact .inr ⟨u,Set.mem_insert_of_mem _ hu,hq⟩
  have hh := hr hz
  have hc := ht.col_at (List.length_pos_iff.mpr hz)
  rw [Nat.add_zero] at hc
  refine ⟨(e0_of_col hc).trans_lt (hh.1.trans_lt (by omega)),?_⟩
  unfold Outside
  rw [e0_of_col hc,e1_of_col hc,e2_of_col hc]
  have hi : col N i = (d,r+2,1) := h.col_at (by simp : 0 < ((d,r+2,1)::(L++R)).length)
  exact hh.2.imp_right fun he => ⟨i,Set.mem_insert _ _,(e0_of_col hi).trans hh.1.symm,(e1_of_col hi).trans he.symm⟩

theorem marker_value (h : Slice N (insert i D) (d+2) (i+1) M) (hi : i < N.length)
    (he : col N p = (d,r+1,0)) (hj : col N i = (d+1,r+2,1)) (hp : Place N D p (d+1) i)
    (ht : Reading (d+2) M x) (hl : Small (d+2) (r+2) M)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p)
    (hprev : ∀ k, i = k+1 → k = p ∨ upg N k ≠ some i)
    (ho : isOT (upper x) = true) :
    cnt N ρ p i = upper x ∧
    ∀ j k, i+1 ≤ j → j < i+1+M.length → upg N j = some k → i+1 ≤ k ∧ k < i+1+M.length := by
  have hm := hp.marker hi hj hg
  have hv : ρ.v p = natT (r+1) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hf' : Values N ρ i := by
    intro q hq hq'
    rcases hq.le.eq_or_lt with rfl|hh
    · rw [e2_of_col hj] at hq';contradiction
    exact hf _ (hp.before (e0_of_col hj) hq hh) hq'
  obtain ⟨hu,hh⟩ := ht.read h hm hs hc hf' (.inr (by rw [e1_of_col hj];exact hl))
  refine ⟨?_,hh⟩
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have ht' (j : Nat) (hj' : j ∈ children N i) : i+1 ≤ j ∧ j < i+1+M.length := by
    rw [h.children_all hm rfl] at hj'
    exact (mem.mp hj').2
  have hb : sumN (one :: (children N i).map (bumpTerm N ρ i)) = one := by
    have hx : ∀ t ∈ (children N i).map (bumpTerm N ρ i), t = z := by
      intro t hq
      obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha,hb⟩ := ht' j hj'
      obtain ⟨_,hpa⟩ := mem_children_iff.mp hj'
      have he' := hs.r0p _ _ hpa
      rw [e0_of_col hj] at he'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
      have hz := h.col_at (show j < M.length by omega)
      rw [e0_of_col hz] at he'
      have hh : entry N 2 (i+1+j) = 0 := (e2_of_col hz).trans (hl j (by omega) he').2
      rw [bumpTerm,if_neg (fun he => by have := e2_of_col he;rw [hh] at this;omega)]
    generalize (children N i).map (bumpTerm N ρ i) = l at hx ⊢
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [hx _ List.mem_cons_self]
      exact ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))
  have ha : sumN ((children N i).map (cnt N ρ i)) = x := by
    rw [h.children_all hm rfl,hu,Mountain.total ht.ot]
  have hnu : isUpg N i ≠ true := by
    simp only [ne_eq,isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨k,hk,hk'⟩
    obtain ⟨_,_,_,he',hh'⟩ := upg_spec hk'
    rcases hh' with hh'|⟨ha,ht'⟩
    · rcases hprev _ hh' with rfl|hh
      · have := e1_of_col he'
        rw [e1_of_col hj,e1_of_col he] at this;omega
      exact hh hk'
    have hx : k < i+1+M.length := by
      by_contra! hx
      have := (h.next (by omega)).1
      have := anc0_e0_lt (anc_between ha _ (by omega : i ≤ i+1+M.length) hx) (by omega)
      rw [e0_of_col hj] at this;omega
    have := (hh _ _ ht' hx hk').1;omega
  obtain ⟨ho',hv'⟩ := hc _ hi
  rw [vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hb] at hv'
  have hw : ρ.v i = wT := by rw [hv'];rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (fun h => hnu h.1),
    ho',oRhs,hw,ha];exact sf_ot ho

theorem marker_list (h : Slice N D d i ((d,r+2,1)::(L++R))) (hl : Floor (d+1) L)
    (hr : Start d r R) (hs : SInvX N) (ha : Place N D p d i) :
    list N p i (i+((d,r+2,1)::(L++R)).length) =
      i :: list N p (i+1+L.length) (i+1+L.length+R.length) := by
  obtain ⟨he,h1,_⟩ := split_marker h hr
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


def Fleet (d r : Nat) (S : Cargo) :=
  ∀ m ∈ S, Reading d (liftBy d m.1) m.2 ∧ Small d (r+2) (liftBy d m.1)

theorem row_read (h : Reading (d+1) Q y) (hsound : Fleet (d+2) r S) (ho : isOT (weight S) = true)
    (hw : Slice N D (d+1) i (row (d+1) (r+1) S ++ Q))
    (hp : Place N D p (d+1) i) (he : col N p = (d,r+1,0)) (hg : Open N p)
    (hprev : ∀ k, i = k+1 → k = p ∨ upg N k ≠ some i)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) :
    (list N p i (i+(row (d+1) (r+1) S ++ Q).length)).map (cnt N ρ p) =
      summands (app (weight S) y) ∧
    ∀ j k, i ≤ j → j < i+(row (d+1) (r+1) S ++ Q).length → upg N j = some k →
      i ≤ k ∧ k < i+(row (d+1) (r+1) S ++ Q).length := by
  induction S generalizing i with
  | nil => exact h.read hw hp hs hc hf (.inl hg)
  | cons m S ih =>
    obtain ⟨M,x⟩ := m
    obtain ⟨ht,hl⟩ := hsound (M,x) List.mem_cons_self
    rw [Mountain.row_cons,List.append_assoc,box,List.cons_append] at hw ⊢
    rw [weight] at ho ⊢
    have hq := row_start h.shape r S
    obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
    have hi : i < N.length := by have := hm.size;omega
    obtain ⟨hx,hy⟩ := marker_value hm hi he hj hp ht hl hs hc hf hg hprev (isOT_app_left ho)
    have hp' : Place N D p (d+1) (i+1+(liftBy (d+1+1) M).length) := by
      apply hp.advance hm.size (by omega)
      intro j hj' hj''
      rcases hj'.eq_or_lt with rfl|hj'
      · exact (e0_of_col hj).symm.le
      exact Nat.le_of_lt (floor hm ht.shape.lower hj' hj'')
    have hpv : ∀ k, i+1+(liftBy (d+1+1) M).length = k+1 →
        k = p ∨ upg N k ≠ some (i+1+(liftBy (d+1+1) M).length) := by
      intro k hk
      right
      intro hu
      by_cases hh : k = i
      · subst k;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu;contradiction
      have := hy _ _ (by omega) (by omega) hu;omega
    obtain ⟨hu,hv⟩ := ih (fun _ hh => hsound _ (List.mem_cons_of_mem _ hh))
      (isOT_app_right ho) hw' hp' hpv
    rw [marker_list hw ht.shape.lower hq hs hp,List.map_cons,hu,hx]
    refine ⟨rfl,?_⟩
    intro j k hj' hh hu'
    rcases hj'.eq_or_lt with rfl|ht'
    · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
    simp only [List.length_cons,List.length_append] at hh ⊢
    simp only [List.length_append] at hv
    by_cases hb : i+1+(liftBy (d+1+1) M).length ≤ j
    · have := hv _ _ hb (by omega) hu';omega
    have := hy _ _ ht' (by omega) hu';omega

theorem tag_cons (hsu : Fleet (d+2) r S) (hsot : isOT (weight S) = true) (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ht' : isOT (app (weight S) a) = true) (he' : sf (node r (app (weight S) a)) = node r c)
    (ho : isOT (app (node r c) b) = true) :
    Reading d (Normal.block r d (row (d+1) (r+1) S ++ L) ++ R) (app (node r c) b) := by
  by_cases hn : S = []
  · subst S; exact plain_cons hl' hr' he' ho
  have hl : Floor (d+1) (row (d+1) (r+1) S ++ L) := fun hi => Mountain.row_floor hl'.shape _ _ hi
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::((row (d+1) (r+1) S ++ L)++R)) _
  refine ⟨Badge.block_layout r hl hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hj : col N (i+1) = (d+1,r+2,1) := by
    cases S with
    | nil => contradiction
    | cons m S =>
      exact h₁.col_at (by simp [row,box] : 0 < (row (d+1) (r+1) (m::S) ++ L).length)
  have hu := ha.no_up he hx (fun _ => .inr (by rw [e1_of_col hj];omega))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Open N i := e2_of_col he
  obtain ⟨ul,vl⟩ := row_read hl' hsu hsot h₁ hp he hg (fun _ h => .inl (Nat.succ.inj h).symm) hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    have hh : sumN (summands (app (weight S) a)) = app (weight S) a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := app (weight S) a) (by simpa [sumN_nil] using ht')
    unfold node at he'
    rw [list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+((row (d+1) (r+1) S ++ L).length)) with hh|hh
  · have := vl _ _ hj hh hu';simp only [List.length_append] at this;omega
  have := vr _ _ hh (by simp at hh ⊢;omega) hu'
  simp only [List.length_append] at this
  omega

#print axioms marker_value
#print axioms tag_cons
end Ytosk.Inverse.Deep

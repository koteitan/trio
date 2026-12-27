import Inverse.DeepCell

/-! # A terminal marker whose child has the same second entry -/
namespace Ytosk.Inverse.Deep
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat}
open Mountain (upper)
open Climb (spike tip pair)
def trail (d r : Nat) : Mat := [(d,r+2,1),(d+1,r+2,0)]

theorem trail_floor (d r : Nat) : Floor d (trail d r) := by
  rintro (_|_|j) hj
  · exact le_rfl
  · exact Nat.le_succ _
  simp [trail] at hj

theorem tip_none (h : Slice N D (d+2) (i+1) (tip d r)) 
    (he : col N p = (d,r+1,0)) (hj : col N i = (d+1,r+2,1)) (hp : Place N D p (d+1) i) :
    par N 1 (i+1) = some p ∧ upg N (i+1) = none := by
  have ht : col N (i+1) = (d+2,r+2,0) := h.col_at (show 0 < (tip d r).length by simp [tip])
  have hp' : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hj,e0_of_col ht];exact ⟨by omega,by omega,fun j h h' => by omega⟩
  have hv : par N 1 (i+1) = some p := by
    rw [par,hp',climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hj,e1_of_col ht];omega),
      hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col ht];omega)]
  refine ⟨hv,?_⟩
  rw [Option.eq_none_iff_forall_ne_some]
  intro j hu
  have hl := upg_succ_lt hu
  have hn : entry N 0 (i+1+1) < d+2 ∧ Outside N D (i+1+1) := h.next hl
  obtain ⟨m,hm,_,hcol,ha⟩ := upg_spec hu
  rw [hv] at hm;cases hm
  have h0 := e0_of_col hcol
  have h2 := e2_of_col hcol
  rw [e0_of_col he] at h0
  rcases ha with rfl|⟨ha,hl'⟩
  · rcases hn.2 with hh|⟨u,hu,hh,_⟩
    · omega
    have ht := (hp.gate u hu).1
    by_cases he' : u = p
    · subst u;rw [e0_of_col he] at hh;omega
    have := anc0_e0_lt ht he'
    rw [e0_of_col he] at this;omega
  have hj' : j = i := by
    by_contra hn'
    have ha' : Anc0 N j i := by
      cases ha with
      | refl => omega
      | step ha hh => rw [hp'] at ha;cases ha;exact hh
    have hlt := anc0_e0_lt ha' hn'
    rw [e0_of_col hj] at hlt;omega
  subst j
  rw [upg,if_neg (by rw [e1_of_col ht,e2_of_col ht];omega),hv] at hu
  simp only at hu
  split at hu
  · cases hu
  rw [hp',climb,if_neg (by simp only [decide_eq_true_eq];intro hh;have := hh.2.2;rw [e0_of_col hj] at this;omega),
    hp.parent (e0_of_col hj)] at hu
  exact (Nat.not_le_of_gt hp.prev) (climb_le (par_lt N 0) _ _ _ hu)

theorem tip_kids (h : Slice N D (d+2) (i+1) (tip d r)) (hj : col N i = (d+1,r+2,1)) :
    children N i = [i+1] ∧ children N (i+1) = [] := by
  have ht : col N (i+1) = (d+2,r+2,0) := h.col_at (show 0 < (tip d r).length by simp [tip])
  have hl : i+1+1 ≤ N.length := h.size
  have hn : i+1+1 < N.length → entry N 0 (i+1+1) < d+2 := fun he => (h.next he).1
  constructor
  · apply eq_of_sorted_mem _ _ (children_sorted _ _) (by simp)
    intro j
    rw [mem_children_iff,List.mem_singleton,par0_spec,e0_of_col hj]
    constructor
    · rintro ⟨hj,hj',ha,hb⟩
      by_contra! h
      have := hn (by omega)
      rcases lt_or_eq_of_le (by omega : i+1+1 ≤ j) with h'|rfl
      · have := hb _ (by omega) h';omega
      omega
    rintro rfl
    rw [e0_of_col ht];exact ⟨hl,by omega,by omega,fun j h h' => by omega⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  rw [mem_children_iff,par0_spec,e0_of_col ht] at hj
  obtain ⟨hj,hj',ha,hb⟩ := hj
  have := hn (by omega)
  rcases lt_or_eq_of_le (by omega : i+1+1 ≤ j) with h'|rfl
  · have := hb _ (by omega) h';omega
  omega

theorem tip_val (h : Slice N D (d+2) (i+1) (tip d r))
    (he : col N p = (d,r+1,0)) (hj : col N i = (d+1,r+2,1)) (hp : Place N D p (d+1) i)
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p)
    (ho : isOT (spike r) = true) : cnt N ρ p i = spike r ∧ upg N (i+1) = none := by
  have ht : col N (i+1) = (d+2,r+2,0) := h.col_at (show 0 < (tip d r).length by simp [tip])
  have hl : i+1+1 ≤ N.length := h.size
  have hv : ρ.v p = natT (r+1) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  obtain ⟨hx,hn⟩ := tip_none h he hj hp
  obtain ⟨h1,h2⟩ := tip_kids h hj
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  have hw : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,
      h1,List.map_singleton,bumpTerm,if_neg (by rw [ht,bump];simp)]
    rfl
  have hv'' : ρ.v (i+1) = idx (r+1) := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    change sf (add _ one) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
  have hu : topped N i = false := by simp [topped,h1,ht,bump]
  refine ⟨?_,hn⟩
  have hs : sf (Om (idx (r+1))) = Om (idx (r+1)) := sf_ot (isOT_arg ho)
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hv'',h2]
  change sf (upper (sumN [sf (Om (idx (r+1)))])) = _
  rw [hs,sumN_cons_zeros (isOT_arg ho) (by simp)]
  exact sf_ot ho

theorem tip_floor (d r : Nat) : Floor (d+2) (tip d r) := by
  rintro (_|i) hi
  · exact le_rfl
  simp [tip] at hi

theorem pair_read (h : Reading (d+1) L a) (ho : isOT (spike r) = true)
    (hw : Slice N D (d+1) i (pair d r ++ L))
    (hp : Place N D p (d+1) i) (he : col N p = (d,r+1,0)) (hg : Open N p)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) :
    (list N p i (i+(pair d r ++ L).length)).map (cnt N ρ p) = summands (app (spike r) a) ∧
    ∀ j k, i ≤ j → j < i+(pair d r ++ L).length → upg N j = some k →
      i ≤ k ∧ k < i+(pair d r ++ L).length := by
  rw [pair,List.cons_append] at hw ⊢
  obtain ⟨hj,hm,hw'⟩ := split_window hw h.shape
  obtain ⟨hx,hy⟩ := tip_val hm he hj hp hc hf hg ho
  have hp' : Place N D p (d+1) (i+1+(tip d r).length) :=
    tail_seat hw (tip_floor _ _) h.shape hp
  obtain ⟨hu,hv⟩ := h.read hw' hp' hs hc hf (.inl hg)
  rw [list_cons hw (tip_floor _ _) h.shape hs hp,List.map_cons,hu,hx]
  refine ⟨rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';contradiction
  simp only [List.length_cons,List.length_append,tip,List.length_nil] at hh hv ⊢
  have := hv _ _ (by omega) (by omega) hu';omega

theorem pair_cons (hsot : isOT (spike r) = true) (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ht' : isOT (app (spike r) a) = true) (he' : sf (node r (app (spike r) a)) = node r c)
    (ho : isOT (app (node r c) b) = true) :
    Reading d (Normal.block r d (pair d r ++ L) ++ R) (app (node r c) b) := by
  have hl : Floor (d+1) (pair d r ++ L) := by
    rintro (_|_|i) hi
    · exact le_rfl
    · exact Nat.le_succ _
    exact hl'.shape.lower (i := i) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::((pair d r ++ L)++R)) _
  refine ⟨Badge.block_layout r hl hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hj : col N (i+1) = (d+1,r+2,1) :=
    h₁.col_at (by simp [pair] : 0 < (pair d r ++ L).length)
  have hu := ha.no_up he hx (fun _ => .inr (by rw [e1_of_col hj];omega))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Open N i := e2_of_col he
  obtain ⟨ul,vl⟩ := pair_read hl' hsot h₁ hp he hg hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    have hh : sumN (summands (app (spike r) a)) = app (spike r) a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := app (spike r) a) (by simpa [sumN_nil] using ht')
    unfold node at he'
    rw [list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+((pair d r ++ L).length)) with hh|hh
  · have := vl _ _ hj hh hu';simp only [List.length_append] at this;omega
  have := vr _ _ hh (by simp at hh ⊢;omega) hu'
  simp only [List.length_append] at this
  omega


#print axioms pair_cons
end Ytosk.Inverse.Deep

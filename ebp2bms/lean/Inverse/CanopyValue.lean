import Inverse.GroveCopies

/-! # An upgraded pair followed by a nonempty lifted matrix -/
namespace Ytosk.Inverse.Canopy
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
variable {S U : Cargo}
open Ramp (prior)
open Normal (many)

def fruit (x : T) := upper (app Lift.W x)
def inside (d r : Nat) (M : Mat) := (d+1,r+1,0)::liftBy (d+1) M
def piece (d r : Nat) (M : Mat) := (d,r+1,1)::inside d r M

theorem inside_floor (ht : Tree M x) (d r : Nat) : Floor (d+1) (inside d r M) := by
  rintro (_|i) hi
  · exact le_rfl
  exact (Deep.ground ht (d+1)).shape.lower (Nat.lt_of_succ_lt_succ hi)


theorem marker (h : Place N D p d i) (hl : i < N.length) (he : col N i = (d,r+1,1)) (ho : Open N p) :
    Place N (insert i D) i (d+1) (i+1) := by
  have hp := h.parent (e0_of_col he)
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj';omega,?_,?_⟩
  · intro j hj
    rcases hj.le.eq_or_lt with rfl|hh
    · exact .inr (Set.mem_insert _ _)
    exact (h.safe _ (h.before (e0_of_col he) hj hh)).imp_right (Set.mem_insert_of_mem _)
  intro j hj
  rcases Set.mem_insert_iff.mp hj with rfl|hj
  · exact ⟨.refl _,e2_of_col he,.inl rfl⟩
  obtain ⟨ha,ht,hh⟩ := h.gate j hj
  obtain ⟨t,ht',hh,hv⟩ := hh.resolve_left (by unfold Open at ho;intro e;subst j;omega)
  exact ⟨.step hp ha,ht,.inr ⟨t,.step hp ht',hh,hv⟩⟩


theorem contents (h : Slice N (insert i D) (d+2) (i+1) (inside (d+1) r M))
    (hi : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (ht : Tree M x) (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p) :
    col N (i+1) = (d+2,r+1,0) ∧ children N (i+1) = [] ∧
    children N i = (i+1)::list N i (i+2) (i+2+M.length) ∧
    (list N i (i+2) (i+2+M.length)).map (cnt N ρ i) = summands x ∧
    Ground N (N.take (i+2)) M (d+1) ∧
    ∀ j k, i+2 ≤ j → j < i+2+M.length → upg N j = some k → i+2 ≤ k ∧ k < i+2+M.length := by
  have hl : i+2+M.length ≤ N.length := by
    have hl := h.size
    simp only [inside,List.length_cons,lift_length] at hl
    omega
  have hm := marker hp (by omega) hi hg
  have hv : Values N ρ i := by
    intro q hq hq'
    rcases hq.le.eq_or_lt with rfl|hh
    · rw [e2_of_col hi] at hq';contradiction
    exact hf _ (hp.before (e0_of_col hi) hq hh) hq'
  have hr := Deep.ground ht (d+2)
  have hh : Floor (d+3) [] := fun {_} h => by contradiction
  change Slice N _ (d+2) (i+1) ((d+2,r+1,0)::([] ++ liftBy (d+2) M)) at h
  obtain ⟨he,hw,hu⟩ := Deep.split_window h hr.shape
  have ha := Deep.tail_seat h hh hr.shape hm
  have hk := h.children_all hm rfl
  rw [Deep.list_cons h hh hr.shape hs hm] at hk
  have hx : Deep.Small (d+2) (entry N 1 i) (liftBy (d+2) M) := by
    rw [e1_of_col hi]
    intro j hj he'
    rw [lift_length] at hj
    have hz : col (liftBy (d+2) M) j = (entry M 0 j+(d+2),entry M 1 j,entry M 2 j) := by
      simp [col,entry,lift_shift,TRIO.shiftr01,List.getD_eq_getElem?_getD,hj]
    rw [e0_of_col hz] at he'
    have h1 := (Tower.inv ht).r01 j (by omega)
    rw [e1_of_col hz,e2_of_col hz,h1,(Tower.inv ht).r12 j h1];exact ⟨by omega,rfl⟩
  obtain ⟨hq,hk'⟩ := hr.read hu ha hs hc hv (.inr hx)
  rw [lift_length] at hk hq hk'
  refine ⟨he,?_,hk,hq,hu.ground rfl rfl (by omega) (Tower.inv ht),hk'⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨hj,hp'⟩ := mem_children_iff.mp hj
  obtain ⟨ha,hb,ht⟩ := (par0_spec _).mp hp'
  rw [e0_of_col he] at hb
  have hh : entry N 0 (i+2) < d+3 := (hw.next (by simp;omega)).1
  rcases (show i+2 ≤ j by omega).eq_or_lt with rfl|hh'
  · omega
  have := ht (i+2) (by omega) hh'
  omega



theorem value (h : Slice N (insert i D) (d+2) (i+1) (inside (d+1) r M))
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p) (hs : SInvX N)
    (htree : Tree M x) (hm : M ≠ []) (ho : isOT (fruit x) = true) :
    ρ.v i = wT ∧ cnt N ρ p i = fruit x ∧ upg N (i+1) = some i ∧
    Clear N p (i+2+M.length) ∧
    ∀ j k, i+2 ≤ j → j < i+2+M.length → upg N j = some k → i+2 ≤ k ∧ k < i+2+M.length := by
  obtain ⟨ht,h2,h1,hq,hw,hup⟩ := contents h hj hp htree hs hc hf hg
  have hl : i+2+M.length ≤ N.length := by
    have := h.size;simp only [inside,List.length_cons,lift_length] at this;omega
  have hlen : (N.take (i+2)).length = i+2 := by simp [show i+2 ≤ N.length by omega]
  have hu : col N (i+2) = (d+2,0,0) := by
    have hd := Principal.head (⟨_,htree.data.1,htree.data.2.1⟩ : trio.State)
    have he' : col N (i+2) = col (liftBy (d+2) M) 0 :=
      h.col_at (show 1 < (inside (d+1) r M).length by simp [inside,lift_length,List.length_pos_iff,hm])
    rw [he'];cases M with
    | nil => contradiction
    | cons c M => change c = _ at hd;subst c;simp [lift_shift,TRIO.shiftr01,col]
  have hm' := List.length_pos_iff.mpr hm

  have hv : ρ.v p = natT (r) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have h0 : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hj,e0_of_col ht];exact ⟨by omega,by omega,fun j h h' => by omega⟩
  have hx : par N 1 (i+1) = some p := by
    rw [par,h0,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hj,e1_of_col ht];omega),
      hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col ht];omega)]
  have hn : upg N (i+1) = some i := by
    rw [upg,if_neg (by rw [e1_of_col ht,e2_of_col ht];omega),hx]
    simp [hu,e0_of_col he,e1_of_col ht,e2_of_col he,h0,climb,hpar,hj,e0_of_col hj,e0_of_col hu]

  have zero (j : Nat) (hj' : j ∈ children N i) : entry N 2 j = 0 := by
    rw [h1] at hj'
    rcases List.mem_cons.mp hj' with rfl|hh
    · exact e2_of_col ht
    obtain ⟨⟨_,hp'⟩,ha,hb⟩ := mem.mp hh
    have he' := hs.r0p _ _ hp'
    rw [e0_of_col hj] at he'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
    have hl' : j < M.length := by omega
    have hz : col N (i+2+j) = col (liftBy (d+2) M) j := by
      rw [show i+2+j = i+1+(j+1) by omega]
      exact h.col_at (show j+1 < (inside (d+1) r M).length by simp [inside,lift_length,hl'])
    have he'' : col (liftBy (d+2) M) j = (entry M 0 j+(d+2),entry M 1 j,entry M 2 j) := by
      simp [col,entry,lift_shift,TRIO.shiftr01,List.getD_eq_getElem?_getD,hl']
    rw [e0_of_col (hz.trans he'')] at he'
    rw [e2_of_col (hz.trans he'')]
    exact (Tower.inv htree).r12 _ ((Tower.inv htree).r01 _ (by omega))
  have hb : sumN (one :: (children N i).map (bumpTerm N ρ i)) = one := by
    apply sumN_cons_zeros (by decide)
    intro a ha
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp ha
    rw [bumpTerm,if_neg (fun he => by have := e2_of_col he;rw [zero j hj'] at this;omega)]
  have htop : topped N i = false := by
    rw [topped]
    cases hd : (children N i).getLast? with
    | none => rw [h1] at hd;simp at hd
    | some j =>
      simp only [decide_eq_false_iff_not]
      intro he'
      have := e2_of_col he'
      rw [zero j (List.mem_of_getLast? hd)] at this;omega
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  have hv0 : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hb]
    cases r <;> rfl
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hv0];cases r <;> rfl
  refine ⟨hv0,?_,hn,?_,hup⟩
  · have hz : ρ.o (i+1) = Lift.W := by rw [ho'',oRhs,hy,h2];rfl
    rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [htop];simp),ho',oRhs,hv0,h1,
      List.map_cons,Lift.clean (e2_of_col ht),hz,hq]
    have hx : sumN (Lift.W::summands x) = app Lift.W x := Graft.fold (l := [Lift.W]) (isOT_arg ho)
    rw [hx];exact sf_ot ho
  intro k hk
  right
  have hh := hw.prev (by omega)
  rw [hlen,show i+2+M.length-1 = k by omega] at hh
  exact hh

theorem prefix_front {ts : List T} (ht : Tree A x) (hne : A ≠ []) (ho : isOT (fruit x) = true) (hl : Floor (d+1) M) (hJ : Port.Start (d+1) r M)
    (hr : ∀ {D : Set Nat} {N : Mat} {i p : Nat} {ρ : Valn},
      Slice N D (d+1) i M → Place N D p (d+1) i → col N p = (d,r,0) → Open N p →
      Clear N p i → SInvX N → Cons N ρ → Values N ρ p →
      (list N p i (i+M.length)).map (cnt N ρ p) = ts ∧
      ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k ∧ k < i+M.length) :
    Front d r (piece (d+1) r A ++ M) (fruit x::ts) := by

  refine ⟨?_,by simp [piece],rfl,?_⟩
  · rintro (_|j) hj
    · exact le_rfl
    by_cases he : j < (inside (d+1) r A).length
    · change d+1 ≤ entry (inside (d+1) r A ++ M) 0 j
      rw [← entry_take _ _ he,List.take_left]
      exact Nat.le_of_lt (inside_floor ht _ _ he)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    change d+1 ≤ entry (inside (d+1) r A ++ M) 0 _
    rw [Blocks.ent_right]
    apply hl
    simp [piece] at hj
    exact hj
  intro D N i p ρ hw hp he hg hs hc hf
  change Slice N D (d+1) i ((d+1,r+1,1)::(inside (d+1) r A ++ M)) at hw
  change ρ.v i = wT ∧ (list N p i (i+((d+1,r+1,1)::(inside (d+1) r A ++ M)).length)).map _ = _ ∧
    ∀ j k, i ≤ j → j < i+((d+1,r+1,1)::(inside (d+1) r A ++ M)).length → upg N j = some k →
      i ≤ k ∧ k < i+((d+1,r+1,1)::(inside (d+1) r A ++ M)).length
  obtain ⟨hj,hm,hw'⟩ := Port.split_marker hw hJ
  obtain ⟨hwv,hx,hy,hz,hu0⟩ := value hm he hj hp hc hf hg hs ht hne ho
  have hp' : Place N D p (d+1) (i+1+(inside (d+1) r A).length) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (inside_floor ht (d+1) r) hj' hj'')
  have hprev : Clear N p (i+1+(inside (d+1) r A).length) := by
    simpa only [inside,List.length_cons,lift_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
  obtain ⟨hu,hv⟩ := hr hw' hp' he hg hprev hs hc hf
  rw [Port.marker_list hw (inside_floor ht _ _) hJ hs hp,List.map_cons,hu,hx]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';cases hu';exact ⟨le_rfl,by simp [inside]⟩
  simp only [List.length_cons,List.length_append,inside,lift_length] at hh hv ⊢
  by_cases hb : i+2+A.length ≤ j
  · have := hv _ _ (by omega) (by omega) hu';omega
  have := hu0 _ _ (by omega) (by omega) hu';omega

#print axioms prefix_front
end Ytosk.Inverse.Canopy

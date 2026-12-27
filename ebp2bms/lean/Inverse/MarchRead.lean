import Inverse.PortRead

/-! # Reading an arbitrary number of upgraded pairs -/
namespace Ytosk.Inverse.March
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor)
open Mountain (box upper row weight Cargo no_bumps child_list Clear)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat} {S U : Cargo}

open Ramp (ridge prior)
open Port (core leaf leaf_floor leaf_kids split_marker marker_list Start)
open Deep (Open)

def chain (d r : Nat) : Nat → Mat
  | 0 => []
  | k+1 => core d r ++ chain d r k

def carry (k : Nat) (x : T) := app (mulT ridge k) x

theorem carry_next (k : Nat) (x : T) : carry (k+1) x = app ridge (carry k x) := by
  rw [carry,mulT,app_assoc];rfl

theorem chain_end (d r k : Nat) : chain d r (k+1) = chain d r k ++ core d r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chain,show chain d r (k+1) ++ core d r = core d r ++ (chain d r k ++ core d r) by rw [chain,List.append_assoc],ih]

variable {ts : List T}

structure Front (d r : Nat) (M : Mat) (ts : List T) : Prop where
  floor : Floor (d+1) M
  pos : 0 < M.length
  head : col M 0 = (d+1,r+1,1)
  read : ∀ {D : Set Nat} {N : Mat} {i p : Nat} {ρ : Valn},
    Slice N D (d+1) i M → Place N D p (d+1) i → col N p = (d,r,0) → Open N p →
    SInvX N → Cons N ρ → Values N ρ p → ρ.v i = wT ∧
    (list N p i (i+M.length)).map (cnt N ρ p) = ts ∧
    ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k ∧ k < i+M.length

theorem first_value (h : Slice N (insert i D) (d+2) (i+1) (leaf d r))
    (hh : i+2 < N.length) (hw' : ρ.v (i+2) = wT)
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1))
    (hj' : col N (i+2) = (d+1,r+1,1))
    (hp : Place N D p (d+1) i) (hp' : Place N D p (d+1) (i+2))
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Deep.Open N p) :
    ρ.v i = wT ∧ cnt N ρ p i = Ramp.ridge ∧ upg N (i+1) = some (i+2) := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (leaf d r).length by simp [leaf])
  have hl : i+2+1 ≤ N.length := hh
  have hv : ρ.v p = natT (r) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hpar' : par N 1 (i+2) = some p := by
    rw [par,hp'.parent (e0_of_col hj'),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj'];omega)]
  have h0 : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hj,e0_of_col ht];exact ⟨by omega,by omega,fun j h h' => by omega⟩
  have hx : par N 1 (i+1) = some p := by
    rw [par,h0,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hj,e1_of_col ht];omega),
      hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col ht];omega)]
  have hn : upg N (i+1) = some (i+2) := by
    rw [upg,if_neg (by rw [e1_of_col ht,e2_of_col ht];omega),hx]
    simp [hpar',hj',e0_of_col he,e1_of_col ht,e2_of_col he]
  obtain ⟨h1,h2⟩ := leaf_kids h hj
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  have hw : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,
      h1,List.map_singleton,bumpTerm,if_neg (by rw [ht,bump];simp)]
    cases r <;> rfl
  have hu : topped N i = false := by simp [topped,h1,ht,bump]
  refine ⟨hw,?_,hn⟩
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hw'];cases r <;> rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hy,h2]
  rfl




theorem Front.push (h : Front d r M ts) : Front d r (core (d+1) r ++ M) (ridge::ts) := by
  refine ⟨?_,by simp [core],rfl,?_⟩
  · rintro (_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    exact h.floor (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))
  intro D N i p ρ hw hp he hg hs hc hf
  have hq : Start (d+1) r M := fun _ => ⟨e0_of_col h.head,.inr (e1_of_col h.head)⟩
  change Slice N D (d+1) i ((d+1,r+1,1)::(leaf d r ++ M)) at hw
  obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
  have hp' : Place N D p (d+1) (i+2) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (Deep.floor hm (leaf_floor d r) hj' hj'')
  have hv : 0 < M.length := h.pos
  have hn : i+2+M.length ≤ N.length := hw'.size
  have hj' : col N (i+2) = (d+1,r+1,1) := (hw'.col_at hv).trans h.head
  obtain ⟨hwv,hu,hh⟩ := h.read (i := i+2) hw' hp' he hg hs hc hf
  obtain ⟨ht,hx,hy⟩ := first_value hm (by omega) hwv he hj hj' hp hp' hc hf hg
  have he' : list N p i (i+(core (d+1) r ++ M).length) = i :: list N p (i+2) (i+2+M.length) :=
    marker_list hw (leaf_floor d r) hq hs hp
  rw [he',List.map_cons,hu,hx]
  refine ⟨ht,rfl,?_⟩
  intro j k hj₀ hlt hu'
  simp only [core,List.length_append,List.length_cons,List.length_nil] at hlt ⊢
  by_cases h0 : j = i
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  by_cases h1 : j = i+1
  · subst j;rw [hy] at hu';cases hu';omega
  have := hh _ _ (by omega) (by omega) hu';omega

theorem Front.extend (h : Front d r M ts) (k : Nat) : Front d r (chain (d+1) r k ++ M) (List.replicate k ridge ++ ts) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [chain,List.append_assoc,List.replicate_succ,List.cons_append];exact ih.push

theorem tip_none (h : Slice N D (d+2) (i+1) (leaf d r))
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i) :
    par N 1 (i+1) = some p ∧ upg N (i+1) = none := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (leaf d r).length by simp [leaf])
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

theorem tip_val (h : Slice N D (d+2) (i+1) (leaf d r))
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p)
    (ho : isOT (prior r) = true) : ρ.v i = wT ∧ cnt N ρ p i = prior r ∧ upg N (i+1) = none := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (leaf d r).length by simp [leaf])
  have hl : i+1+1 ≤ N.length := h.size
  have hv : ρ.v p = natT (r) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  obtain ⟨hx,hn⟩ := tip_none h he hj hp
  obtain ⟨h1,h2⟩ := leaf_kids h hj
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  have hw : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,
      h1,List.map_singleton,bumpTerm,if_neg (by rw [ht,bump];simp)]
    cases r <;> rfl
  have hv'' : ρ.v (i+1) = idx (r) := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    change sf (add _ one) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
  have hu : topped N i = false := by simp [topped,h1,ht,bump]
  refine ⟨hw,?_,hn⟩
  have hs : sf (Om (idx (r))) = Om (idx (r)) := sf_ot (isOT_arg ho)
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hv'',h2]
  change sf (upper (sumN [sf (Om (idx (r)))])) = _
  rw [hs]
  change sf (upper (sumN [node r z])) = _
  rw [sumN_cons_zeros (isOT_arg ho) (by simp)]
  exact sf_ot ho


theorem terminal (h : Reading (d+1) L a) (r : Nat) :
    Front d r (core (d+1) r ++ L) (summands (app (prior r) a)) := by
  refine ⟨?_,by simp [core],rfl,?_⟩
  · rintro (_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    exact h.shape.lower (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))
  intro D N i p ρ hw hp he hg hs hc hf
  change Slice N D (d+1) i ((d+1,r+1,1)::(leaf d r ++ L)) at hw
  change ρ.v i = wT ∧ (list N p i (i+((d+1,r+1,1)::(leaf d r ++ L)).length)).map _ = _ ∧
    ∀ j k, i ≤ j → j < i+((d+1,r+1,1)::(leaf d r ++ L)).length → upg N j = some k →
      i ≤ k ∧ k < i+((d+1,r+1,1)::(leaf d r ++ L)).length
  have ho := isOT_arg (Ramp.prior_root r)
  obtain ⟨hj,hm,hw'⟩ := Deep.split_window hw h.shape
  obtain ⟨hwv,hx,hy⟩ := tip_val hm he hj hp hc hf hg ho
  have hp' : Place N D p (d+1) (i+1+(leaf d r).length) :=
    Deep.tail_seat hw (leaf_floor _ _) h.shape hp
  obtain ⟨hu,hv⟩ := h.read hw' hp' hs hc hf (.inl hg)
  rw [Deep.list_cons hw (leaf_floor _ _) h.shape hs hp,List.map_cons,hu,hx]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';contradiction
  simp only [List.length_cons,List.length_append,leaf,List.length_nil] at hh hv ⊢
  have := hv _ _ (by omega) (by omega) hu';omega


theorem run (h : Reading (d+1) L a) (r k : Nat) :
    Front d r (chain (d+1) r (k+1) ++ L) (summands (app (carry k (prior r)) a)) := by
  rw [chain_end,List.append_assoc,carry,app_assoc,summands_app,summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩]
  exact (terminal h r).extend k

theorem loaded (h : Reading (d+1) L a) (hsound : Sound S) (hn : S ≠ []) (hf' : Port.First S)
    (ho : isOT (weight S) = true) (r k : Nat) :
    Front d r (chain (d+1) r k ++ (row (d+1) r S ++ L)) (summands (carry k (app (weight S) a))) := by
  rw [carry,summands_app,summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩]
  apply Front.extend
  refine ⟨Mountain.row_floor h.shape r S,?_,?_,?_⟩
  · cases S with
    | nil => contradiction
    | cons m S => simp [row,box]
  · cases S with
    | nil => contradiction
    | cons => rfl
  intro D N i p ρ hw hp he hg hs hc hf
  obtain ⟨h₁,h₂⟩ := Port.row_read h hsound ho hw hp he hg (.inr hf') hs hc hf
  exact ⟨h₁ hn,h₂⟩

open Mountain (bare)
open Port (row_start)
def flag (d r n : Nat) : Mat := core d r ++ (d,r+1,1)::row d r (bare n)

theorem crest_val (h : Slice N (insert i D) (d+2) (i+1) (leaf d r))
    (h' : Slice N (insert (i+2) D) (d+2) (i+2+1) [])
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1))
    (hj' : col N (i+2) = (d+1,r+1,1))
    (hp : Place N D p (d+1) i) (hp' : Place N D p (d+1) (i+2))
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p) :
    ρ.v i = wT ∧ cnt N ρ p i = ridge ∧ upg N (i+1) = some (i+2) ∧ cnt N ρ p (i+2) = z := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (leaf d r).length by simp [leaf])
  have hl : i+2+1 ≤ N.length := h'.size
  have hv : ρ.v p = natT (r) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hpar' : par N 1 (i+2) = some p := by
    rw [par,hp'.parent (e0_of_col hj'),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj'];omega)]
  have h0 : par N 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hj,e0_of_col ht];exact ⟨by omega,by omega,fun j h h' => by omega⟩
  have hx : par N 1 (i+1) = some p := by
    rw [par,h0,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hj,e1_of_col ht];omega),
      hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col ht];omega)]
  have hn : upg N (i+1) = some (i+2) := by
    rw [upg,if_neg (by rw [e1_of_col ht,e2_of_col ht];omega),hx]
    simp [hpar',hj',e0_of_col he,e1_of_col ht,e2_of_col he]
  obtain ⟨h1,h2⟩ := leaf_kids h hj
  have h3 : children N (i+2) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hh
    rw [mem_children_iff,par0_spec,e0_of_col hj'] at hh
    obtain ⟨hj,hj',ha,hb⟩ := hh
    have hl' : entry N 0 (i+2+1) < d+2 := (h'.next (by simp;omega)).1
    rcases lt_or_eq_of_le (by omega : i+2+1 ≤ j) with h'|rfl
    · have := hb _ (by omega) h';omega
    omega
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  have hw : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,
      h1,List.map_singleton,bumpTerm,if_neg (by rw [ht,bump];simp)]
    cases r <;> rfl
  have hw' : ρ.v (i+2) = wT := by
    rw [(hc _ hl).2,vRhs,e1_of_col hj',e2_of_col hj',if_neg (by omega),if_neg (by decide),hpar',vOpt,hv,h3]
    cases r <;> rfl
  have hu : topped N i = false := by simp [topped,h1,ht,bump]
  have ht' : isUpg N (i+2) = true := List.any_eq_true.mpr ⟨i+1,List.mem_range.mpr (by omega),by simp [hn]⟩
  refine ⟨hw,?_,hn,by simp [cnt,ht',topped,h3]⟩
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hw'];cases r <;> rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hy,h2]
  rfl




theorem flagged (h : Reading (d+1) L a) (r n : Nat) :
    Front d r (flag (d+1) r n ++ L) (ridge :: z :: summands (app (weight (bare n)) a)) := by
  refine ⟨?_,by simp [flag,core],rfl,?_⟩
  · rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact le_rfl
    exact Mountain.row_floor h.shape r (bare n)
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  intro D N i p ρ hw hp he hg hs hc hf
  let J := row (d+1) r (bare n) ++ L
  let Q : Mat := (d+1,r+1,1)::([] ++ J)
  have hq : Start (d+1) r Q := fun _ => ⟨rfl,.inr rfl⟩
  change Slice N D (d+1) i ((d+1,r+1,1)::(leaf d r ++ Q)) at hw
  obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
  change Slice N D (d+1) (i+2) ((d+1,r+1,1)::([]++J)) at hw'
  have hl : Start (d+1) r J := row_start h.shape _ _
  obtain ⟨hj',hm',hw''⟩ := split_marker hw' hl
  have hp' : Place N D p (d+1) (i+2) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (leaf_floor d r) hj' hj'')
  obtain ⟨hwv,hx,hy,hz⟩ := crest_val hm (split_marker hw' hl).2.1 he hj hj' hp hp' hc hf hg
  have hf' : Floor (d+2) [] := fun {_} hh => by contradiction
  have hp'' : Place N D p (d+1) (i+2+1) := by
    apply hp'.advance hm'.size (by omega)
    intro j h0 h1
    simp at h1
    rw [show j = i+2 by omega]
    exact (e0_of_col hj').symm.le
  have hv' : ∀ k, i+2+1 = k+1 → k = p ∨ upg N k = none := by
    intro k he
    rw [← Nat.succ.inj he,upg,if_pos (.inr (.inl (e2_of_col hj')))]
    simp
  obtain ⟨_,hu,hv⟩ := Port.row_read h (Mountain.bare_bundle n).sound (Mountain.bare_bundle n).ot hw'' hp'' he hg (.inl hv') hs hc hf
  have he' := marker_list hw (leaf_floor d r) hq hs hp
  have he'' := marker_list hw' hf' hl hs hp'
  change list N p i (i+(flag (d+1) r n ++ L).length) = i :: list N p (i+2) (i+2+Q.length) at he'
  rw [he',show list N p (i+2) (i+2+Q.length) = _ from he'',List.map_cons,List.map_cons,hu,hx,hz]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj₀ hh hu'
  simp only [flag,core,List.length_append,List.length_cons,List.length_nil] at hh ⊢
  by_cases h0 : j = i
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  by_cases h1 : j = i+1
  · subst j;rw [hy] at hu';cases hu';omega
  by_cases h2 : j = i+2
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj')))] at hu';contradiction
  simp only [List.length_append,List.length_nil] at hv
  have := hv _ _ (by omega) (by omega) hu';omega



def Read (d r : Nat) (M : Mat) (x : T) := ∃ ts, Front d r M ts ∧ sumN ts = x

theorem run_read (h : Reading (d+1) L a)
    (ho : isOT (app (carry k (prior r)) a) = true) :
    Read d r (chain (d+1) r (k+1) ++ L) (app (carry k (prior r)) a) :=
  ⟨_,run h r k,Mountain.total ho⟩

theorem loaded_read (h : Reading (d+1) L a) (hsound : Sound S) (hn : S ≠ []) (hf' : Port.First S)
    (ho : isOT (app (carry k (weight S)) a) = true) :
    Read d r (chain (d+1) r k ++ row (d+1) r S ++ L) (app (carry k (weight S)) a) := by
  rw [List.append_assoc,carry,app_assoc]
  have hw := isOT_app_right (isOT_app_left ho)
  rw [carry,app_assoc] at ho
  exact ⟨_,loaded h hsound hn hf' hw r k,Mountain.total ho⟩

theorem flagged_read (h : Reading (d+1) L a)
    (ho : isOT (app (carry (k+1) (weight (bare n))) a) = true) :
    Read d r (chain (d+1) r (k+1) ++ (d+1,r+1,1)::row (d+1) r (bare n) ++ L)
      (app (carry (k+1) (weight (bare n))) a) := by
  rw [chain_end,List.append_assoc,List.append_assoc,← List.append_assoc (core _ _)]
  refine ⟨_,(flagged h r n).extend k,?_⟩
  rw [carry,app_assoc] at ho ⊢
  have hm := isOT_mulT Ramp.ridge_ot ⟨_,_,rfl⟩ (k+1)
  have he : sumN (List.replicate k ridge ++ [ridge,z]) = mulT ridge (k+1) := by
    have hh : sumN (List.replicate k ridge ++ [ridge]) = mulT ridge (k+1) := by
      have hg := Mountain.total hm
      rw [summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩,List.replicate_succ'] at hg
      exact hg
    rw [show [ridge,z] = [ridge] ++ [z] by rfl,← List.append_assoc]
    rw [sumN,List.foldl_append]
    change sf (add (sumN (List.replicate k ridge ++ [ridge])) z) = _
    rw [hh,add_z_right,sf_ot hm]
  have ht := Graft.fold (l := List.replicate k ridge ++ [ridge,z]) (t := app (weight (bare n)) a)
    (by rw [he];exact ho)
  rw [he,List.append_assoc] at ht
  exact ht


theorem Read.cons (h : Read d (r+1) L a) (hr' : Reading d R b)
    (he' : sf (node r a) = node r c) (ho : isOT (app (node r c) b) = true) :
    Reading d (Normal.block r d L ++ R) (app (node r c) b) := by
  obtain ⟨ts,hts,rfl⟩ := h
  have hl : Floor (d+1) L := hts.floor
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::(L++R)) _
  refine ⟨Badge.block_layout r hl hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := Deep.restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := Deep.split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hj : col N (i+1) = (d+1,r+2,1) :=
    (h₁.col_at hts.pos).trans hts.head
  have hu := ha.no_up he hx (fun _ => .inr (by rw [e1_of_col hj];omega))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Deep.Open N i := e2_of_col he
  obtain ⟨_,ul,vl⟩ := hts.read h₁ hp he hg hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (Deep.tail_seat h hl hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    unfold node at he'
    rw [Deep.list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+(L.length)) with hh|hh
  · have := vl _ _ hj hh hu';omega
  have := vr _ _ hh (by omega) hu'
  omega



def base (M : Mat) := (0,0,0)::M
theorem Read.atomic (h : Read 0 0 M x) : Atomic (base M) := by
  obtain ⟨_,ht,_⟩ := h
  refine ⟨by simp [base],?_⟩
  rintro (_|i) hi hl
  · omega
  exact ht.floor (Nat.lt_of_succ_lt_succ hl)


theorem Read.arg (h : Read 0 0 M x) (hs : Principal.standard (base M)) : Snoc.arg (base M) = x := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have ha : Deep.Place (base M) ∅ 0 1 1 :=
    ⟨by decide,Nat.succ_le_of_lt (List.length_pos_iff.mpr h.atomic.1),rfl,
     by intro j hj hj';omega,fun j hj => by rw [Nat.eq_zero_of_le_zero hj.le];exact .inl rfl,by simp⟩
  have hf : Deep.Values (base M) (valuation (base M)) 0 := by
    intro q hq _
    rw [Nat.eq_zero_of_le_zero hq.le,(consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl];rfl

  have hw : Deep.Slice (base M) ∅ 1 1 M := by
    unfold base
    refine ⟨by simp [Nat.add_comm],?_,by simp [Nat.add_comm]⟩
    rw [Nat.add_comm,← List.length_cons (a := (0,0,0)),List.take_length];rfl
  obtain ⟨ts,ht,rfl⟩ := h
  have he := (ht.read hw ha rfl rfl hi (consistent hs.1 hs.2) hf).2.1
  rw [← hw.children_all ha rfl] at he
  rw [Snoc.arg,he]

theorem Read.roots (h : Read 0 0 M x) (hs : Principal.standard (base M)) (ho : isOT (psi z x z) = true) :
    Roots (base M) (psi z x z) := by
  have he := Snoc.root_formula h.atomic hs.1 hs.2 (by rw [h.arg hs];exact isOT_arg ho)
  have hh := sp_fold x z ho
  rw [sp_eq_spArg] at hh
  rw [h.arg hs,(psi.inj hh).2.1] at he
  change (valuation (base M)).o 0 = psi z x z at he
  rw [← he]
  exact Forest.atom (consistent hs.1 hs.2) h.atomic hs.1 hs.2 (by rw [he];exact ho)

#print axioms run_read
#print axioms loaded_read
#print axioms flagged_read
#print axioms Read.cons
#print axioms Read.roots
end Ytosk.Inverse.March

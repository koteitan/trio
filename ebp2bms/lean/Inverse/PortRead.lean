import Inverse.CrestRead

/-! # Nonempty forests following an upgraded pair -/
namespace Ytosk.Inverse.Port
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor)
open Mountain (box upper row weight Cargo no_bumps child_list Clear)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat} {S U : Cargo}

def First (L : Cargo) := ∀ m S, L = m::S → m.1 ≠ []

theorem First.left (h : First (S++U)) : First S := by
  rintro m S rfl
  exact h m (S++U) rfl

theorem First.extend (h : First S) (hn : S ≠ []) : First (S++U) := by
  cases S with
  | nil => contradiction
  | cons m S => rintro m' S' hh;cases hh;exact h _ _ rfl

theorem topped_false (h : Ground N (N.take (i+1)) M d) (hi : i < N.length)
    (he : entry N 0 i = d) (ht : Tree M x) (hm : M ≠ []) : topped N i = false := by
  have h0 : 0 ∈ roots M := mem_roots.mpr ⟨List.length_pos_iff.mpr hm,Principal.head ⟨M,ht.data.1,ht.data.2.1⟩⟩
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  rw [topped,child_list h hi he]
  cases hg : ((roots M).map (i+1+·)).getLast? with
  | none =>
    have hh := List.getLast?_eq_none_iff.mp hg
    simp at hh
    rw [hh] at h0;contradiction
  | some j =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hg)
    have hz := h.clean hu
    rw [hl] at hz
    simp only [decide_eq_false_iff_not]
    intro he
    have := e2_of_col he
    rw [hz] at this;omega

def Start (d r : Nat) (M : Mat) := M ≠ [] → entry M 0 0 = d ∧ (entry M 2 0 = 0 ∨ entry M 1 0 = r+1)

theorem row_start (h : Layout d Q) (r : Nat) (S : Cargo) : Start d r (row d r S ++ Q) := by
  cases S with
  | nil => exact fun hm => ⟨(h.head hm).1,.inl (h.head hm).2⟩
  | cons => exact fun _ => ⟨rfl,.inr rfl⟩

theorem split_marker (h : Slice N D d i ((d,r+1,1)::(L++R))) (hr : Start d r R) :
    col N i = (d,r+1,1) ∧ Slice N (insert i D) (d+1) (i+1) L ∧ Slice N D d (i+1+L.length) R := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,List.length_append,
    show i+(L.length+R.length+1) = i+1+L.length+R.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,r+1,1)] := by
    have hx := front (A := N.take i ++ [(d,r+1,1)]) (M := L++R) (N := N)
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
  refine ⟨h.col_at (by simp : 0 < ((d,r+1,1)::(L++R)).length),⟨by omega,h2,?_⟩,ht⟩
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
  have hi : col N i = (d,r+1,1) := h.col_at (by simp : 0 < ((d,r+1,1)::(L++R)).length)
  exact hh.2.imp_right fun he => ⟨i,Set.mem_insert _ _,(e0_of_col hi).trans hh.1.symm,(e1_of_col hi).trans he.symm⟩

theorem marker_list (h : Slice N D d i ((d,r+1,1)::(L++R))) (hl : Floor (d+1) L)
    (hr : Start d r R) (hs : SInvX N) (ha : Place N D p d i) :
    list N p i (i+((d,r+1,1)::(L++R)).length) =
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


theorem loaded (h : Ground N (N.take (i+1)) M (d+1)) (hi : i < N.length)
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (ht : Tree M x) (hc : Cons N ρ) (hv : ρ.v p = natT r) (hprev : Clear N p i ∨ M ≠ [])
    (ho : isOT (upper x) = true) : ρ.v i = wT ∧ cnt N ρ p i = upper x := by
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hpar : par N 1 i = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hu : ¬ (isUpg N i = true ∧ topped N i = true) := by
    rintro ⟨hu,htop⟩
    rcases hprev with hprev|hm
    case inr => rw [topped_false h hi (e0_of_col hj) ht hm] at htop;contradiction
    simp only [isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq] at hu
    obtain ⟨k,hk,hu⟩ := hu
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
  refine ⟨hw,?_⟩
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg hu,
    ho',oRhs,hw,ha];exact sf_ot ho

theorem row_read (h : Reading (d+1) Q y) (hsound : Sound S) (ho : isOT (weight S) = true)
    (hw : Slice N D (d+1) i (row (d+1) r S ++ Q))
    (hp : Place N D p (d+1) i) (he : col N p = (d,r,0)) (hg : Deep.Open N p)
    (hprev : Clear N p i ∨ First S)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) :
    (S ≠ [] → ρ.v i = wT) ∧
    (list N p i (i+(row (d+1) r S ++ Q).length)).map (cnt N ρ p) =
      summands (app (weight S) y) ∧
    ∀ j k, i ≤ j → j < i+(row (d+1) r S ++ Q).length → upg N j = some k →
      i ≤ k ∧ k < i+(row (d+1) r S ++ Q).length := by
  induction S generalizing i with
  | nil => exact ⟨by simp,h.read hw hp hs hc hf (.inl hg)⟩
  | cons m S ih =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := hsound (M,x) List.mem_cons_self
    have hread := Deep.ground ht (d+2)
    rw [Mountain.row_cons,List.append_assoc,box,List.cons_append] at hw ⊢
    rw [weight] at ho ⊢
    have hq := row_start h.shape r S
    obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
    have hi : i < N.length := by have := hm.size;omega
    have hv : ρ.v p = natT r := by rw [hf _ (.refl _) hg,e1_of_col he]
    have hG := hm.ground rfl rfl (by omega) (Tower.inv ht)
    obtain ⟨hwv,hx⟩ := loaded hG hi he hj hp ht hc hv
      (hprev.imp_right fun h => h _ _ rfl) (isOT_app_left ho)
    have he' : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
    have hy (j k : Nat) (ha : i+1 ≤ j) (hb : j < i+1+(liftBy (d+1+1) M).length)
        (hu : upg N j = some k) : i+1 ≤ k ∧ k < i+1+(liftBy (d+1+1) M).length := by
      rw [lift_length] at hb ⊢
      have hh := (hG.source (by rw [he'];exact ha) (by rw [he'];exact hb) hu).1
      rw [he'] at hh
      refine ⟨hh,?_⟩
      rcases (Classical.choose_spec (upg_spec hu)).2.2.2 with rfl|⟨_,hh⟩
      · by_contra! hl'
        have hv := hG.prev (by omega)
        rw [he',show i+1+M.length-1 = j by omega,hu] at hv
        contradiction
      omega
    have hp' : Place N D p (d+1) (i+1+(liftBy (d+1+1) M).length) := by
      apply hp.advance hm.size (by omega)
      intro j hj' hj''
      rcases hj'.eq_or_lt with rfl|hj'
      · exact (e0_of_col hj).symm.le
      exact Nat.le_of_lt (floor hm hread.shape.lower hj' hj'')
    have hpv : Clear N p (i+1+(liftBy (d+1+1) M).length) := by
      intro k hk
      right
      rw [lift_length] at hk
      by_cases hh : k = i
      · subst k;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))]
      have := hG.prev (by omega)
      rwa [he',show i+1+M.length-1 = k by omega] at this
    obtain ⟨_,hu,hv⟩ := ih (fun _ hh => hsound _ (List.mem_cons_of_mem _ hh))
      (isOT_app_right ho) hw' hp' (.inl hpv)
    rw [marker_list hw hread.shape.lower hq hs hp,List.map_cons,hu,hx]
    refine ⟨fun _ => hwv,rfl,?_⟩
    intro j k hj' hh hu'
    rcases hj'.eq_or_lt with rfl|ht'
    · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
    simp only [List.length_cons,List.length_append] at hh ⊢
    simp only [List.length_append] at hv
    by_cases hb : i+1+(liftBy (d+1+1) M).length ≤ j
    · have := hv _ _ hb (by omega) hu';omega
    have := hy _ _ ht' (by omega) hu';omega


def train (d r : Nat) (S : Cargo) : Mat := [(d,r+1,1),(d+1,r+1,0)] ++ row d r S
def load (S : Cargo) : Cargo := ([],Lift.W)::S
def value (S : Cargo) := weight (load S)

theorem train_floor (h : Layout d L) (r : Nat) (S : Cargo) : Floor d (train d r S ++ L) := by
  rw [train,List.append_assoc]
  rintro (_|_|i) hi
  · exact le_rfl
  · exact Nat.le_succ _
  exact Mountain.row_floor h r S (i := i) (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))

def leaf (d r : Nat) : Mat := [(d+2,r+1,0)]
theorem leaf_kids (h : Slice N D (d+2) (i+1) (leaf d r)) (hj : col N i = (d+1,r+1,1)) :
    children N i = [i+1] ∧ children N (i+1) = [] := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (leaf d r).length by simp [leaf])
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

theorem leaf_floor (d r : Nat) : Floor (d+2) (leaf d r) := by
  rintro (_|i) hi
  · exact le_rfl
  simp [leaf] at hi

theorem first_value (h : Slice N (insert i D) (d+2) (i+1) (leaf d r))
    (hh : i+2 < N.length) (hw' : ρ.v (i+2) = wT)
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1))
    (hj' : col N (i+2) = (d+1,r+1,1))
    (hp : Place N D p (d+1) i) (hp' : Place N D p (d+1) (i+2))
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Deep.Open N p) :
    cnt N ρ p i = Ramp.ridge ∧ upg N (i+1) = some (i+2) := by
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
  refine ⟨?_,hn⟩
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hw'];cases r <;> rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hy,h2]
  rfl




theorem train_read (h : Reading (d+1) L a) (hsound : Sound S) (hn : S ≠ []) (hf' : First S)
    (ho : isOT (weight S) = true)
    (hw : Slice N D (d+1) i (train (d+1) r S ++ L))
    (hp : Place N D p (d+1) i) (he : col N p = (d,r,0)) (hg : Deep.Open N p)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) :
    (list N p i (i+(train (d+1) r S ++ L).length)).map (cnt N ρ p) = summands (app (value S) a) ∧
    ∀ j k, i ≤ j → j < i+(train (d+1) r S ++ L).length → upg N j = some k →
      i ≤ k ∧ k < i+(train (d+1) r S ++ L).length := by
  let J := row (d+1) r S ++ L
  have hq : Start (d+1) r J := row_start h.shape _ _
  change Slice N D (d+1) i ((d+1,r+1,1)::(leaf d r ++ J)) at hw
  obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
  have hp' : Place N D p (d+1) (i+2) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (leaf_floor d r) hj' hj'')
  have hn' : 0 < J.length := by
    cases S with
    | nil => contradiction
    | cons m S => simp [J,row,box]
  have hj' : col N (i+2) = (d+1,r+1,1) := by
    have he' : col J 0 = (d+1,r+1,1) := by
      cases S with
      | nil => contradiction
      | cons => rfl
    exact (hw'.col_at hn').trans he'
  obtain ⟨hu0,hu,hv⟩ := row_read h hsound ho hw' hp' he hg (.inr hf') hs hc hf
  have hh : i+2 < N.length := by
    have ht : i+2+J.length ≤ N.length := hw'.size
    omega
  obtain ⟨hx,hy⟩ := first_value hm hh (hu0 hn) he hj hj' hp hp' hc hf hg
  have he' := marker_list hw (leaf_floor d r) hq hs hp
  change list N p i (i+(train (d+1) r S ++ L).length) = i :: list N p (i+1+(leaf d r).length) (i+1+(leaf d r).length+(row (d+1) r S ++ L).length) at he'
  rw [he',List.map_cons,hu,hx,value,load,weight,app_assoc]
  refine ⟨rfl,?_⟩
  intro j k hj₀ hlt hu'
  simp only [train,List.length_append,List.length_cons,List.length_nil] at hlt ⊢
  by_cases h0 : j = i
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  have hx' : 0 < (row (d+1) r S).length := by
    cases S with
    | nil => contradiction
    | cons => simp [row,box]
  by_cases h1 : j = i+1
  · subst j;rw [hy] at hu';cases hu';omega
  simp only [List.length_append,leaf,List.length_cons,List.length_nil] at hv
  have := hv _ _ (by omega) (by omega) hu';omega


def core (d r : Nat) : Mat := [(d,r+1,1),(d+1,r+1,0)]
theorem split (d r : Nat) (S : Cargo) : train d r S = core d r ++ row d r S := rfl

theorem value_eq (S : Cargo) : value S = app Ramp.ridge (weight S) := rfl

structure Valid (S : Cargo)  : Prop extends Mountain.Bundle S where
  first : First S
  ordered : isOT (value S) = true

theorem Valid.nil : Valid [] := ⟨.nil,by simp [First],Ramp.ridge_ot⟩

theorem Valid.mass (h : Valid S) : Mountain.Mass (value S) :=
  ⟨h.ordered,(Mountain.upper_ge _).trans (le_app_self _ _),fun _ hq => Mountain.weight_mem hq⟩

theorem Valid.node (h : Valid S) (r : Nat) : isOT (Levels.node r (value S)) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_natT _,h.ordered,rfl,z_le _,?_⟩
  intro q hq
  rw [value_eq,comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt (Ramp.ridge_node r) _ hq).trans_le (le_app_self _ _)
  have hh := comps_lt (h.toBundle.node r) _ hq
  apply hh.trans_le
  rw [value_eq,Ramp.ridge,← add_eq_app h.ordered]
  exact add_le_add_right _ Ramp.ridge_ot h.ot (z_le _)
theorem train_cons (hv : Valid S) (hn : S ≠ []) (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ht' : isOT (app (value S) a) = true) (he' : sf (node r (app (value S) a)) = node r c)
    (ho : isOT (app (node r c) b) = true) :
    Reading d (Normal.block r d (train (d+1) (r+1) S ++ L) ++ R) (app (node r c) b) := by
  have hl : Floor (d+1) (train (d+1) (r+1) S ++ L) := train_floor hl'.shape (r+1) S
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::((train (d+1) (r+1) S ++ L)++R)) _
  refine ⟨Badge.block_layout r hl hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := Deep.restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := Deep.split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hj : col N (i+1) = (d+1,r+2,1) :=
    h₁.col_at (by simp [train] : 0 < (train (d+1) (r+1) S ++ L).length)
  have hu := ha.no_up he hx (fun _ => .inr (by rw [e1_of_col hj];omega))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Deep.Open N i := e2_of_col he
  obtain ⟨ul,vl⟩ := train_read hl' hv.sound hn hv.first hv.ot h₁ hp he hg hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (Deep.tail_seat h hl hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    have hh := Mountain.total ht'
    unfold node at he'
    rw [Deep.list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+((train (d+1) (r+1) S ++ L).length)) with hh|hh
  · have := vl _ _ hj hh hu';simp only [List.length_append] at this;omega
  have := vr _ _ hh (by simp at hh ⊢;omega) hu'
  simp only [List.length_append] at this
  omega


#print axioms train_cons
end Ytosk.Inverse.Port

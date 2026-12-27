import Inverse.RampOmega

/-! # A marker upgraded by the next sibling -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest Graft Deep
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Mountain (upper)
open Climb (tip)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat}

def crest (d r : Nat) : Mat := [(d,r+2,1),(d+1,r+2,0),(d,r+2,1)]
def ridge := upper Lift.W
theorem ridge_ot : isOT ridge = true := by decide
theorem ridge_node (r : Nat) : isOT (node r ridge) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,ridge_ot,rfl,z_le _,fun _ hq =>
    comps_lt Climb.ot _ (comps_mono (z_le _) hq)⟩

theorem crest_val (h : Slice N (insert i D) (d+2) (i+1) (tip d r))
    (h' : Slice N (insert (i+2) D) (d+2) (i+2+1) [])
    (he : col N p = (d,r+1,0)) (hj : col N i = (d+1,r+2,1))
    (hj' : col N (i+2) = (d+1,r+2,1))
    (hp : Place N D p (d+1) i) (hp' : Place N D p (d+1) (i+2))
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p) :
    cnt N ρ p i = ridge ∧ upg N (i+1) = some (i+2) ∧ cnt N ρ p (i+2) = z := by
  have ht : col N (i+1) = (d+2,r+2,0) := h.col_at (show 0 < (tip d r).length by simp [tip])
  have hl : i+2+1 ≤ N.length := h'.size
  have hv : ρ.v p = natT (r+1) := by rw [hf _ (.refl _) hg,e1_of_col he]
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
  obtain ⟨h1,h2⟩ := tip_kids h hj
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
    rfl
  have hw' : ρ.v (i+2) = wT := by
    rw [(hc _ hl).2,vRhs,e1_of_col hj',e2_of_col hj',if_neg (by omega),if_neg (by decide),hpar',vOpt,hv,h3]
    rfl
  have hu : topped N i = false := by simp [topped,h1,ht,bump]
  have ht' : isUpg N (i+2) = true := List.any_eq_true.mpr ⟨i+1,List.mem_range.mpr (by omega),by simp [hn]⟩
  refine ⟨?_,hn,by simp [cnt,ht',topped,h3]⟩
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hw'];rfl
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [hu];simp),ho',oRhs,hw,h1,
    List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hy,h2]
  rfl



open Mountain (row bare bare_weight bare_row pile weight tags Cargo)

def face (d r n : Nat) : Mat := crest d r ++ row d (r+1) (bare n)
def cargo (n : Nat) : Cargo := ([],Lift.W)::bare n
def snow (n : Nat) := weight (cargo n)
theorem snow_eq (n : Nat) : snow n = app ridge (weight (bare n)) := rfl

theorem snow_ot (n : Nat) : isOT (snow n) = true := by
  rw [snow_eq,bare_weight]
  apply isOT_app_of ridge_ot (Parade.pile_ot n)
  intro q hq
  rw [List.mem_singleton.mp hq]
  cases n with
  | zero => exact z_le _
  | succ n => exact Mountain.upper_ge _

theorem snow_mass (n : Nat) : Mountain.Mass (snow n) :=
  ⟨snow_ot _,(Mountain.upper_ge _).trans (le_app_self _ _),fun _ hq => Mountain.weight_mem hq⟩

theorem snow_root (n : Nat) (ha : isOT a = true) : isOT (psi a (snow n) z) = true := by
  refine isOT_psi_iff.mpr ⟨ha,snow_ot _,rfl,z_le _,?_⟩
  intro q hq
  rw [snow_eq,bare_weight,comps_app] at hq
  rcases List.mem_append.mp hq with h|h
  · exact (comps_lt Climb.ot _ (comps_mono (z_le _) h)).trans_le (le_app_self _ _)
  have hh : ∀ q ∈ comps z Lift.W, q < Lift.W := by decide
  exact (hh _ (comps_mono (z_le _) (comps_mulT _ _ h))).trans_le (snow_mass _).ge

theorem snow_node (r n : Nat) : isOT (node r (snow n)) = true := snow_root n (isOT_natT _)

theorem bare_fleet (d r n : Nat) : Fleet d r (bare n) := by
  intro m hm
  obtain rfl : m = ([],z) := (List.mem_replicate.mp hm).2
  refine ⟨ground Normal.empty_tree _,?_⟩
  simp [Deep.Small,lift_nil]

theorem face_floor (h : Layout d L) (r n : Nat) : Floor d (face d r n ++ L) := by
  rw [face,List.append_assoc]
  rintro (_|_|_|i) hi
  · exact le_rfl
  · exact Nat.le_succ _
  · exact le_rfl
  exact Mountain.row_floor h (r+1) (bare n) (i := i) (Nat.lt_of_succ_lt_succ
    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem crest_read (h : Reading (d+1) L a) (hw : Slice N D (d+1) i (face (d+1) r n ++ L))
    (hp : Place N D p (d+1) i) (he : col N p = (d,r+1,0)) (hg : Open N p)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) :
    (list N p i (i+(face (d+1) r n ++ L).length)).map (cnt N ρ p) = ridge :: z :: summands (app (weight (bare n)) a) ∧
    ∀ j k, i ≤ j → j < i+(face (d+1) r n ++ L).length → upg N j = some k →
      i ≤ k ∧ k < i+(face (d+1) r n ++ L).length := by
  let J := row (d+1) (r+1) (bare n) ++ L
  let Q : Mat := (d+1,r+2,1)::([] ++ J)
  have hq : Start (d+1) r Q := fun _ => ⟨rfl,.inr rfl⟩
  change Slice N D (d+1) i ((d+1,r+2,1)::(tip d r ++ Q)) at hw
  obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
  change Slice N D (d+1) (i+2) ((d+1,r+2,1)::([]++J)) at hw'
  have hl : Start (d+1) r J := row_start h.shape _ _
  obtain ⟨hj',hm',hw''⟩ := split_marker hw' hl
  have hp' : Place N D p (d+1) (i+2) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (tip_floor d r) hj' hj'')
  obtain ⟨hx,hy,hz⟩ := crest_val hm (split_marker hw' hl).2.1 he hj hj' hp hp' hc hf hg
  have hf' : Floor (d+2) [] := fun {_} hh => by contradiction
  have hp'' : Place N D p (d+1) (i+2+1) := by
    apply hp'.advance hm'.size (by omega)
    intro j h0 h1
    simp at h1
    rw [show j = i+2 by omega]
    exact (e0_of_col hj').symm.le
  have hv' : ∀ k, i+2+1 = k+1 → k = p ∨ upg N k ≠ some (i+2+1) := by
    intro k he
    rw [← Nat.succ.inj he,upg,if_pos (.inr (.inl (e2_of_col hj')))]
    simp
  obtain ⟨hu,hv⟩ := Deep.row_read h (bare_fleet _ _ n) (Mountain.bare_bundle n).ot hw'' hp'' he hg hv' hs hc hf
  have he' := marker_list hw (tip_floor d r) hq hs hp
  have he'' := marker_list hw' hf' hl hs hp'
  change list N p i (i+(face (d+1) r n ++ L).length) = i :: list N p (i+2) (i+2+Q.length) at he'
  rw [he',show list N p (i+2) (i+2+Q.length) = _ from he'',List.map_cons,List.map_cons,hu,hx,hz]
  refine ⟨rfl,?_⟩
  intro j k hj₀ hh hu'
  simp only [face,crest,List.length_append,List.length_cons,List.length_nil] at hh ⊢
  by_cases h0 : j = i
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  by_cases h1 : j = i+1
  · subst j;rw [hy] at hu';cases hu';omega
  by_cases h2 : j = i+2
  · subst j;rw [upg,if_pos (.inr (.inl (e2_of_col hj')))] at hu';contradiction
  simp only [List.length_append,List.length_nil] at hv
  have := hv _ _ (by omega) (by omega) hu';omega

theorem crest_cons (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ht' : isOT (app (snow n) a) = true) (he' : sf (node r (app (snow n) a)) = node r c)
    (ho : isOT (app (node r c) b) = true) :
    Reading d (Normal.block r d (face (d+1) r n ++ L) ++ R) (app (node r c) b) := by
  have hl : Floor (d+1) (face (d+1) r n ++ L) := face_floor hl'.shape r n
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::((face (d+1) r n ++ L)++R)) _
  refine ⟨Badge.block_layout r hl hr,ho,?_⟩
  intro D N i p ρ h ha hs hc hf hh
  obtain ⟨hx,hy⟩ := restrict hh
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hi he hx
  have hj : col N (i+1) = (d+1,r+2,1) :=
    h₁.col_at (by simp [face,crest] : 0 < (face (d+1) r n ++ L).length)
  have hu := ha.no_up he hx (fun _ => .inr (by rw [e1_of_col hj];omega))
  have hpv := ha.finite hc hs hf hi he hx hu
  have hg : Open N i := e2_of_col he
  obtain ⟨ul,vl⟩ := crest_read hl' h₁ hp he hg hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl hr ha) hs hc hf hy
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i) hg,e1_of_col he]; rfl
    have hh : sumN (ridge :: z :: summands (app (weight (bare n)) a)) = app (snow n) a := by
      rw [snow_eq,app_assoc] at ht' ⊢
      change sumN (summands (app ridge (app (weight (bare n)) a))) = _
      simpa [sumN_nil] using Graft.fold (l := []) (t := app ridge (app (weight (bare n)) a)) (by simpa [sumN_nil] using ht')
    unfold node at he'
    rw [list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj' ⊢
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+((face (d+1) r n ++ L).length)) with hh|hh
  · have := vl _ _ hj hh hu';simp only [List.length_append] at this;omega
  have := vr _ _ hh (by simp at hh ⊢;omega) hu'
  simp only [List.length_append] at this
  omega


#print axioms crest_cons
end Ytosk.Inverse.Ramp

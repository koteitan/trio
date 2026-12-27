import Inverse.GroveLimit
import Inverse.WeakFaceCut

/-! # An initial segment with value psi_w(W_w + 1) at every finite index -/
namespace Ytosk.Inverse.Grove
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
namespace Peak


def pair (d r : Nat) : Mat := [(d+2,r+1,0),(d+2,0,0)]

def top (r d : Nat) : Mat := [(d,r+1,1),(d+1,r+1,0),(d+1,0,0)]

theorem lower (d r : Nat) : Floor (d+2) (pair d r) := by
  intro j hj
  change j < 2 at hj
  interval_cases j <;> exact le_rfl

theorem kids (h : Slice N D (d+2) (i+1) (pair d r)) (hj : col N i = (d+1,r+1,1)) :
    children N i = [i+1,i+2] ∧ children N (i+1) = [] ∧ children N (i+2) = [] := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (pair d r).length by simp [pair])
  have hu : col N (i+2) = (d+2,0,0) := h.col_at (show 1 < (pair d r).length by simp [pair])
  have hl : i+3 ≤ N.length := h.size
  have hn : i+3 < N.length → entry N 0 (i+3) < d+2 := fun he => (h.next he).1
  have gap {k j : Nat} (hp : i ≤ k) (hk : k ≤ i+2) (he : j ∈ children N k)
      (hg : d+1 ≤ entry N 0 k) : j ≤ i+2 := by
    rw [mem_children_iff,par0_spec] at he
    obtain ⟨hl,_,ha,hb⟩ := he
    by_contra! h
    have := hn (by omega)
    rcases lt_or_eq_of_le (by omega : i+3 ≤ j) with h'|rfl
    · have := hb _ (by omega) h';omega
    omega
  refine ⟨?_,?_,?_⟩
  · apply eq_of_sorted_mem _ _ (children_sorted _ _) (by simp)
    intro j
    rw [List.mem_cons,List.mem_singleton]
    constructor
    · intro h
      have := gap le_rfl (by omega) h (e0_of_col hj).ge
      have := par_lt _ _ _ _ (mem_children_iff.mp h).2;omega
    rintro (rfl|rfl)
    · rw [mem_children_iff,par0_spec,e0_of_col ht,e0_of_col hj]
      exact ⟨by omega,by omega,by omega,by intros;omega⟩
    rw [mem_children_iff,par0_spec,e0_of_col hu,e0_of_col hj]
    exact ⟨by omega,by omega,by omega,fun k hk hi => by rw [show k = i+1 by omega,e0_of_col ht]⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have hh := gap (by omega) (by omega) hj (by rw [e0_of_col ht];omega)
    rw [mem_children_iff,par0_spec,e0_of_col ht] at hj
    obtain ⟨_,hj,ha,_⟩ := hj
    rw [show j = i+2 by omega,e0_of_col hu] at ha;omega
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  have hh := gap (by omega) (by omega) hj (by rw [e0_of_col hu];omega)
  have := par_lt _ _ _ _ (mem_children_iff.mp hj).2;omega

theorem value {E : Set Nat} (h : Slice N E (d+2) (i+1) (pair d r))
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p) :
    ρ.v i = wT ∧ cnt N ρ p i = threshold ∧ upg N (i+1) = some i ∧ upg N (i+2) = none := by
  have ht : col N (i+1) = (d+2,r+1,0) := h.col_at (show 0 < (pair d r).length by simp [pair])
  have hu : col N (i+2) = (d+2,0,0) := h.col_at (show 1 < (pair d r).length by simp [pair])
  have hl : i+3 ≤ N.length := h.size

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
  obtain ⟨h1,h2,h3⟩ := kids h hj
  obtain ⟨ho',hv'⟩ := hc _ (show i < N.length by omega)
  obtain ⟨ho'',hv''⟩ := hc _ (show i+1 < N.length by omega)
  obtain ⟨ho3,hv3⟩ := hc _ (show i+2 < N.length by omega)
  have hw : ρ.v i = wT := by
    rw [hv',vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,
      h1,List.map_cons,List.map_singleton,bumpTerm,if_neg (by rw [ht,bump];simp),
      bumpTerm,if_neg (by rw [hu,bump];simp)]
    cases r <;> rfl
  have htop : topped N i = false := by simp [topped,h1,hu,bump]
  refine ⟨hw,?_,hn,by rw [upg,if_pos (.inl (e1_of_col hu))]⟩
  have hy : ρ.v (i+1) = wT := by
    rw [hv'',vRhs,e1_of_col ht,e2_of_col ht,if_neg (by omega),if_pos rfl,hx,vOpt,hv,hn]
    simp only [hw];cases r <;> rfl
  rw [vRhs,if_pos (e1_of_col hu)] at hv3
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by rw [htop];simp),ho',oRhs,hw,h1,
    List.map_cons,List.map_singleton,Lift.clean (e2_of_col ht),ho'',oRhs,hy,h2,
    Lift.clean (e2_of_col hu),ho3,oRhs,hv3,h3]
  rfl


theorem terminal (h : Reading (d+1) L a) (r : Nat) :
    Front d r (top r (d+1) ++ L) (summands (app (threshold) a)) := by
  refine ⟨?_,by simp [top],rfl,?_⟩
  · rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    exact h.shape.lower (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  intro D N i p ρ hw hp he hg hs hc hf
  change Slice N D (d+1) i ((d+1,r+1,1)::(pair d r ++ L)) at hw
  change ρ.v i = wT ∧ (list N p i (i+((d+1,r+1,1)::(pair d r ++ L)).length)).map _ = _ ∧
    ∀ j k, i ≤ j → j < i+((d+1,r+1,1)::(pair d r ++ L)).length → upg N j = some k →
      i ≤ k ∧ k < i+((d+1,r+1,1)::(pair d r ++ L)).length
  obtain ⟨hj,hm,hw'⟩ := Deep.split_window hw h.shape
  obtain ⟨hwv,hx,hy,hz⟩ := value hm he hj hp hc hf hg
  have hp' : Place N D p (d+1) (i+1+(pair d r).length) :=
    Deep.tail_seat hw (lower _ _) h.shape hp
  obtain ⟨hu,hv⟩ := h.read hw' hp' hs hc hf (.inl hg)
  rw [Deep.list_cons hw (lower _ _) h.shape hs hp,List.map_cons,hu,hx]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';cases hu';exact ⟨le_rfl,by simp [pair]⟩
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hz] at hu';contradiction
  simp only [List.length_cons,List.length_append,pair,List.length_nil] at hh hv ⊢
  have := hv _ _ (by omega) (by omega) hu';omega



theorem basic (r : Nat) : Top r (top (r+1)) threshold := by
  refine ⟨?_,?_,?_,Fan.to_node (by decide) r,?_⟩
  · intro d j hj
    change j < 3 at hj
    interval_cases j <;> first | exact le_rfl | exact Nat.le_succ _
  · intro d e
    simp [Deep.shift,top,Nat.add_comm]
  · intro d n
    simp [top,lift_shift,TRIO.shiftr01,Nat.add_right_comm]
  intro d M y h ho
  exact ⟨_,terminal h _,Mountain.total ho⟩

theorem expand_top (P : Mat) (d r n : Nat) :
    expand (P ++ top r d) n = P ++ March.chain d r n := by
  let N := P ++ top r d
  have h2 : col N P.length = (d,r+1,1) := Blocks.col_right P (top r d) 0
  have h3 : col N (P.length+1) = (d+1,r+1,0) := Blocks.col_right P (top r d) 1
  have h4 : col N (P.length+2) = (d+1,0,0) := Blocks.col_right P (top r d) 2
  have hl : N.length = P.length+3 := by simp [N,top]
  have hu : N.length-1 = P.length+2 := by omega
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col h4,e2_of_col h4]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,hu,par0_spec,e0_of_col h2,e0_of_col h4]
    exact ⟨by omega,by omega,fun i hi hi' => by rw [show i = P.length+1 by omega,e0_of_col h3]⟩
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col h4]; simp
  have hg (j : Nat) : TRIO.gcopy N P.length 2 0 0 j = Port.core d r := by
    simp [TRIO.gcopy,List.range'_succ,← entry_eq,e0_of_col h2,e0_of_col h3,
      e1_of_col h2,e1_of_col h3,e2_of_col h2,e2_of_col h3,Port.core]
  have he : (List.range n).flatMap (fun _ => Port.core d r) = March.chain d r n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,March.chain_end];simp
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,show N.take P.length = P from List.take_left,
    show N.length-1-P.length = 2 by omega,TRIO.gcopies]
  simp only [hg,he]


theorem sequence (n : Nat) : fs threshold (natT n) = mulT ridge n := by
  rw [Weak.Upper.threshold,upper,fs_succ_arg];rfl

def stage (r d n : Nat) := March.chain (d+1) (r+1) (n+2) ++ [(d+1,r+2,1)]

theorem limit (r : Nat) : Limit r (top (r+1)) threshold (fun n => n+2) (stage r) := by
  refine ⟨basic _,by decide,?_⟩
  intro n
  refine ⟨by omega,.inr ⟨Ramp.mass_high (Fan.mass_one (by decide)) _,?_⟩,?_⟩
  · rw [sequence];exact Ramp.mass_high (Fan.mult_mass _) _
  intro d
  refine ⟨n+1,by omega,fun P => ?_⟩
  rw [show P ++ Normal.block r d (top (r+1) (d+1)) =
        P ++ [(d,r+1,0)] ++ top (r+1) (d+1) by simp [Normal.block],
      show P ++ Normal.block r d (stage r d n) =
        P ++ [(d,r+1,0)] ++ stage r d n by simp [Normal.block]]
  refine ⟨[(d+1,r+2,1)],[(d+2,r+2,0)],?_,?_⟩
  · rw [expand_top];simp only [stage,List.append_assoc]
  rw [expand_top,March.chain_end _ _ (n+2),stage];simp only [List.append_assoc];rfl

theorem run (g : T) (r d : Nat) : Run g (idx r) d (top (r+1) d) threshold threshold := by
  apply Run.extra (limit r)
  intro i n
  rw [sequence];exact (suppressed g (i+1) r (n+1)).body

#print axioms basic
#print axioms run
end Peak
end Ytosk.Inverse.Grove


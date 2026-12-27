import Inverse.MarchCopies
import Inverse.MarchSlope

/-! # A row of nested markers after repeated pairs -/
namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (chain carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Woods (list mem sorted)
open Deep (Place Slice Values Open floor marker_list split_marker row_start)
variable {Q : Mat} {j p : Nat} {D : Set Nat} {ρ : Valn}

def train (d r m : Nat) (S : Cargo) := March.chain d r m ++ row d r S
def cost (m : Nat) (S : Cargo) := carry m (weight S)
def allowed (m : Nat) (S : Cargo) : Prop := m = 0 ∨ S ≠ []
theorem train_floor (h : Layout d L) (r m : Nat) (S : Cargo) : Floor d (train d r m S ++ L) := by
  induction m with
  | zero => exact Mountain.row_floor h _ _
  | succ m ih =>
    rintro (_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    exact ih (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))

theorem marker_value (h : Slice N (insert i D) (d+2) (i+1) M) (hi : i < N.length)
    (he : col N p = (d,r+1,0)) (hj : col N i = (d+1,r+2,1)) (hp : Place N D p (d+1) i)
    (ht : Reading (d+2) M x) (hl : Small (d+2) (r+2) M)
    (hs : SInvX N) (hc : Cons N ρ) (hf : Values N ρ p) (hg : Open N p)
    (hn : M ≠ [])
    (ho : isOT (upper x) = true) :
    ρ.v i = wT ∧ cnt N ρ p i = upper x ∧
    ∀ j k, i+1 ≤ j → j < i+1+M.length → upg N j = some k → i+1 ≤ k ∧ k < i+1+M.length := by
  have hm := hp.marker hi hj hg
  have hv : ρ.v p = natT (r+1) := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hf' : Values N ρ i := by
    intro q hq hq'
    rcases hq.le.eq_or_lt with rfl|hh
    · rw [e2_of_col hj] at hq';contradiction
    exact hf _ (hp.before (e0_of_col hj) hq hh) hq'
  obtain ⟨hu,hh⟩ := ht.read h hm hs hc hf' (.inr (by rw [e1_of_col hj];exact hl))
  suffices ρ.v i = wT ∧ cnt N ρ p i = upper x from ⟨this.1,this.2,hh⟩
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

  have hnu : topped N i = false := by
    have hj0 : i+1 ∈ children N i := by
      have hz := h.col_at (List.length_pos_iff.mpr hn)
      have hs := h.size
      rw [Nat.add_zero] at hz
      rw [mem_children_iff,par0_spec,e0_of_col hj,show entry N 0 (i+1) = d+2 from (e0_of_col hz).trans (ht.shape.head hn).1]
      exact ⟨by have := List.length_pos_iff.mpr hn;omega,by omega,by omega,fun j h h' => by omega⟩
    rw [topped]
    cases he' : (children N i).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp he'] at hj0;contradiction
    | some j =>
      have hj' := List.mem_of_getLast? he'
      obtain ⟨ha,hb⟩ := ht' j hj'
      have hv := hs.r0p _ _ (mem_children_iff.mp hj').2
      rw [e0_of_col hj] at hv
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
      have hz := h.col_at (show j < M.length by omega)
      rw [e0_of_col hz] at hv
      have hh : entry N 2 (i+1+j) = 0 := (e2_of_col hz).trans (hl j (by omega) hv).2
      simp only [decide_eq_false_iff_not]
      intro he
      have := e2_of_col he
      omega
  obtain ⟨ho',hv'⟩ := hc _ hi
  rw [vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hb] at hv'
  have hw : ρ.v i = wT := by rw [hv'];rfl
  refine ⟨hw,?_⟩
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (by simp [hnu]),
    ho',oRhs,hw,ha];exact sf_ot ho


theorem row_front (h : Reading (d+1) Q y) (hsound : Fleet (d+2) r S) (ho : isOT (weight S) = true)
    (hn : S ≠ []) (hf' : Port.First S) :
    March.Front d (r+1) (row (d+1) (r+1) S ++ Q) (summands (app (weight S) y)) := by
  cases S with
  | nil => contradiction
  | cons m S =>
    refine ⟨Mountain.row_floor h.shape _ _,by simp [row,box],rfl,?_⟩
    intro D N i p ρ hw hp he hg hs hc hf
    obtain ⟨M,x⟩ := m
    obtain ⟨ht,hl⟩ := hsound (M,x) List.mem_cons_self
    rw [Mountain.row_cons,List.append_assoc,box,List.cons_append] at hw ⊢
    rw [weight] at ho ⊢
    have hq := row_start h.shape r S
    obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
    have hi : i < N.length := by have := hm.size;omega
    obtain ⟨hv0,hx,hy⟩ := marker_value hm hi he hj hp ht hl hs hc hf hg (by apply List.length_pos_iff.mp;rw [Groups.lift_length];exact List.length_pos_iff.mpr (hf' _ _ rfl)) (isOT_app_left ho)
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
    obtain ⟨hu,hv⟩ := Deep.row_read h (fun _ hh => hsound _ (List.mem_cons_of_mem _ hh))
      (isOT_app_right ho) hw' hp' he hg hpv hs hc hf
    rw [marker_list hw ht.shape.lower hq hs hp,List.map_cons,hu,hx]
    refine ⟨hv0,rfl,?_⟩
    intro j k hj' hh hu'
    rcases hj'.eq_or_lt with rfl|ht'
    · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
    simp only [List.length_cons,List.length_append] at hh ⊢
    simp only [List.length_append] at hv
    by_cases hb : i+1+(liftBy (d+1+1) M).length ≤ j
    · have := hv _ _ hb (by omega) hu';omega
    have := hy _ _ ht' (by omega) hu';omega


theorem train_read (h : Reading (d+1) Q y) (hsound : Fleet (d+2) r S)
    (ho : isOT (app (cost m S) y) = true) (hn : S ≠ []) (hf' : Port.First S) :
    March.Read d (r+1) (train (d+1) (r+1) m S ++ Q) (app (cost m S) y) := by
  have ht := (row_front h hsound (isOT_app_right (isOT_app_left ho)) hn hf').extend m
  rw [train,List.append_assoc]
  refine ⟨_,ht,?_⟩
  have hu := Mountain.total ho
  rw [cost,carry,app_assoc,summands_app,summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩] at hu
  rw [cost,carry,app_assoc];exact hu

#print axioms train_read
end Ytosk.Inverse.Fan

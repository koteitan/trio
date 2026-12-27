import Inverse.MountainActive

/-! # Expansion of a block of markers, including the case of a root -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Normal (Frame feed block)
variable {a x y v b g : T} {r k d i n s : Nat} {A L M : Mat}

def band (d r k : Nat) : Mat := (d,r,0)::tags (d+1) r k
def flight (d r k n : Nat) : Mat :=
  (List.range n).flatMap fun j => band (d+j) (r+j) k

theorem flight_next (d r k n : Nat) :
    flight d r k (n+1) = band d r k ++ flight (d+1) (r+1) k n := by
  simp [flight,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem flight_end (d r k n : Nat) :
    flight d r k (n+1) = flight d r k n ++ band (d+n) (r+n) k := by
  simp [flight,List.range_succ]

theorem expand_band (A : Mat) (d r k n : Nat) :
    expand (A ++ band d r (k+1)) n = A ++ flight d r k n := by
  let Q := A ++ band d r (k+1)
  let m := A.length
  have hl : Q.length = m+(k+1)+1 := by simp [Q,m,band]; omega
  have hh : Q.length-1 = m+(k+1) := by omega
  have hd : col Q m = (d,r,0) := Blocks.col_right _ (band d r (k+1)) 0
  have hc (i : Nat) (hi : m < i) (hj : i < Q.length) : col Q i = (d+1,r+1,1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show m+1+j = m+(j+1) by omega]
    change col (A ++ band d r (k+1)) (A.length+_) = _
    rw [Blocks.col_right]
    simp [band,tags,col,List.getD_eq_getElem?_getD,show j < k+1 by omega]
  have hp (i : Nat) (hi : m < i) (hj : i < Q.length) : par Q 1 i = some m := by
    have h0 : par Q 0 i = some m := by
      rw [par0_spec,e0_of_col hd,e0_of_col (hc i hi hj)]
      exact ⟨hi,by omega,by intro j hj hj';rw [e0_of_col (hc j hj (by omega))]⟩
    rw [par,h0,Ytosk.climb,if_pos (by rw [e1_of_col hd,e1_of_col (hc i hi hj),decide_eq_true_eq];omega)]
  have ht := hc (Q.length-1) (by omega) (by omega)
  have hs : TRIO.srow Q (Q.length-1) = 2 := by
    simp [TRIO.srow,← entry_eq,e2_of_col ht]
  have hpar : par Q (TRIO.srow Q (Q.length-1)) (Q.length-1) = some m := by
    rw [hs,par,hp _ (by omega) (by omega),Ytosk.climb,if_pos (by rw [e2_of_col hd,e2_of_col ht];decide)]
  have hg (j : Nat) : TRIO.gcopy Q m (k+1) 1 1 j = band (d+j) (r+j) k := by
    apply List.ext_getElem (by simp [band])
    intro i hi _
    have hi' : i < k+1 := by simpa using hi
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    cases i with
    | zero =>
      simp [band,e0_of_col hd,e1_of_col hd,e2_of_col hd,TRIO.le1_refl (by omega : m < Q.length)]
    | succ i =>
      have he := hc (m+(i+1)) (by omega) (by omega)
      have hu : TRIO.le1 Q m (m+(i+1)) :=
        ⟨by omega,by omega,.single ((par1_iff Q (by omega : m+(i+1)<Q.length)).mp
          (hp _ (by omega) (by omega)))⟩
      simp [band,tags,hu,e0_of_col he,e1_of_col he,e2_of_col he];omega
  change expand Q n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [← entry_eq,e0_of_col ht] at this;omega) hpar,hs]
  have hx : Q.take m = A := List.take_left
  simp only [← entry_eq,e0_of_col ht,e0_of_col hd,e1_of_col ht,e1_of_col hd]
  simp [TRIO.gexp,hx,TRIO.gcopies,hg,flight,hh]

def ledge (k r l : Nat) := app (pile k) (node r (pile l))

theorem pile_mono : StrictMono pile := strictMono_nat_of_lt_succ (mulT_lt_succ ⟨_,_,rfl⟩)

theorem pile_node (r k : Nat) : isOT (node r (pile k)) = true := by
  cases k with
  | zero => exact isOT_om.mpr (isOT_natT _)
  | succ k => exact Pile.nodeOT ⟨_,rfl⟩ (isOT_natT _)

theorem pile_order (k r : Nat) (ho : isOT (node r y) = true) :
    isOT (app (pile k) (node r y)) = true := by
  apply isOT_app_of (isOT_mulT (by decide : isOT Lift.W = true) ⟨_,_,rfl⟩ _) ho
  intro q hq;rw [summands_mulT ⟨_,_,rfl⟩ k q hq];exact (Normal.small_node _ _).le

theorem ledge_gt (k r l : Nat) : pile k < ledge k r l := lt_app_of (by simp [node])

theorem ledge_ot (ha : isOT a = true) {l : Nat} (hle : l ≤ k) (r : Nat) :
    isOT (psi a (ledge k r l) z) = true := by
  refine isOT_psi_iff.mpr ⟨ha,pile_order k r (pile_node r l),rfl,z_le _,?_⟩
  intro q hq
  rw [ledge,comps_app] at hq
  refine lt_of_le_of_lt ?_ (ledge_gt k r l)
  have small (i : Nat) (hi : i ≤ k) (hh : q ∈ comps z (pile i)) : q ≤ pile k := by
    cases i with
    | zero => contradiction
    | succ i =>
      have hc : ∀ q ∈ comps z Lift.W, q < Lift.W := by decide
      exact (hc q (comps_mulT _ _ hh)).le.trans ((Pile.ge ⟨i,rfl⟩).trans (pile_mono.monotone hi))
  rcases List.mem_append.mp hq with h|h
  · exact small _ le_rfl (comps_mono (z_le _) h)
  have hv := comps_mono (z_le _) h
  rw [node,comps,if_neg (show ¬ lt (idx r) z = true from not_lt_z _)] at hv
  simp only [List.mem_append,List.mem_cons,comps,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|hh|hh
  · exact pile_mono.monotone hle
  · exact small _ hle hh
  rw [comps_natT _ _ hh];exact z_le _

theorem ledge_link (ha : isOT a = true) {l : Nat} (hle : l ≤ k) (r : Nat) :
    Link a (pile k) (pile k) r (pile l) ∧ feed a (pile k) r (pile l) = ledge k r l := by
  have hl := pile_mono.monotone hle
  have ho := pile_node r l
  have ht := pile_order k r ho
  have he : feed a (pile k) r (pile l) = ledge k r l :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact ledge_ot ha hle _,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem ledge_cut {l : Nat} (hr : r < s) :
    cut (idx (r+1)) (ledge k s l) = ledge k s l := by
  have hh : AllGe (idx (r+1)) (ledge k s l) := by
    apply allGe_of_summands
    intro q hq
    rw [ledge,summands_app] at hq
    rcases List.mem_append.mp hq with h|h
    · rw [summands_mulT ⟨_,_,rfl⟩ k q h]
      exact (Normal.small_node (r+1) z).asymm
    rw [List.mem_singleton.mp h]
    exact fun h => (Strip.mono.monotone (show r+1+1 ≤ s+1 by omega)).not_gt (psi_lt_om_iff.mp h)
  simpa using cut_app (d := z) (by trivial) hh

theorem erase_ledge (ha : isOT a = true) (hl : a < idx r) (hr : r < s)
    {l : Nat} (hle : l ≤ k) :
    Link a (pile k) (pile k) r (ledge k s l) ∧ feed a (pile k) r (ledge k s l) = ledge k s l := by
  have hh := ledge_ot (a := idx r) (isOT_natT _) hle s
  have he : feed a z r (ledge k s l) = ledge k s l := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (ledge_gt k s l),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,ledge_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (ledge k s l) z) (psi (idx r) (ledge k s l) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := ledge_ot ha hle s
  have hf : Frame a (pile k) z r (ledge k s l) := ⟨hh,he.symm ▸ hv,pile_order k r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (ledge_gt k s l)).trans he⟩
  cases k with
  | zero => exact ⟨fun _ _ => Normal.small_node _ _,.inl hf⟩
  | succ k =>
    have hp : Pile (pile (k+1)) := ⟨_,rfl⟩
    exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp.mass,hl,⟨_,rfl,by simp [node],Normal.small_node _ _⟩,hf⟩⟩

theorem run_tags (g : T) (d r k : Nat) :
    Run g (idx r) d (tags d (r+1) k) (pile k) (pile k) := by
  rw [← bare_row,← bare_weight];exact .mark (bare_bundle k)

def trail (d r k n l : Nat) := flight d (r+1) k n ++ band (d+n) (r+1+n) l

theorem trail_run (g a : T) (ha : isOT a = true) (hl : a < idx r)
    (hp : Run g a d L (pile k) (pile k)) {l : Nat} (hle : l ≤ k) (n : Nat) :
    ∃ x, Run g a d (L ++ trail d r k n l) x (ledge k (r+n) l) := by
  induction n generalizing d r a L with
  | zero =>
    obtain ⟨hf,he⟩ := ledge_link ha hle r
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach (run_tags ..) hf⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (idx r) (r := r+1) (d := d+1) (isOT_natT _) (Strip.mono (by omega)) (run_tags ..)
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := erase_ledge ha hl (show r < r+(n+1) by omega) hle
    have ht : trail d r k (n+1) l = band d (r+1) k ++ trail (d+1) (r+1) k n l := by
      rw [trail,flight_next,trail,List.append_assoc,show d+1+n = d+(n+1) by omega,
        show r+1+1+n = r+1+(n+1) by omega]
    rw [← he,ht]
    exact ⟨_,hp.attach hx hf⟩

#print axioms expand_band
#print axioms trail_run
end Ytosk.Inverse.Mountain

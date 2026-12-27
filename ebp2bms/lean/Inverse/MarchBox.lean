import Inverse.MarchSlope

/-! # Reading a shifted payload using only its own roots -/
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


open Groups
open Port (split_marker marker_list)
open Principal (standard)

structure Data (M : Mat) (x : T) : Prop where
  std : standard M
  roots : Roots M x

theorem Data.inv (h : Data M x) : SInvX M := (sInvX_std' h.std.1).resolve_left h.std.2

theorem values (h : Ground N P M d) (ht : Data M x) (hc : Cons N ρ) :
    ((roots M).map (P.length + ·)).map ρ.o = summands x := by
  have hv : Cons (liftBy d M) (Graft.inside P ρ) := by
    apply restrict (weak d h.inv)
    change ∀ i, P.length ≤ i → i < (slice d P M).length →
      ρ.o i = oRhs (slice d P M) ρ i ∧ ρ.v i = vRhs (slice d P M) ρ i
    rw [slice_length,← h.pre]
    intro i hi hl
    rw [h.same_o hl hi,h.same_v hl hi]
    exact hc i (hl.trans_le h.size)
  obtain ⟨rk,hrk⟩ := rk_std ht.std.1 ht.std.2
  have he := ht.roots.eq [] _ rk (revert_lift h.inv hv) hrk
  simpa [Graft.inside,ix,Function.comp_def] using he

theorem no_bumps (h : Ground N (N.take (i+1)) M d) (hi : i < N.length)
    (he : entry N 0 i = d) (ht : Data M x) (hc : Cons N ρ) :
    sumN (one :: (children N i).map (bumpTerm N ρ i)) = one ∧
    sumN ((children N i).map (cnt N ρ i)) = x := by
  have hl : (N.take (i+1)).length = i+1 := by simp [show i+1 ≤ N.length by omega]
  have hh : ∀ j ∈ children N i, entry N 2 j = 0 := by
    intro j hj
    rw [child_list h hi he] at hj
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hj
    simpa only [hl] using h.clean hl'
  constructor
  · have hu : ∀ t ∈ (children N i).map (bumpTerm N ρ i), t = z := by
      intro t hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      rw [bumpTerm,if_neg (fun he => by have := e2_of_col he;rw [hh j hj] at this;contradiction)]
    generalize (children N i).map (bumpTerm N ρ i) = l at hu ⊢
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [hu _ List.mem_cons_self]
      exact ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
  have hv := values h ht hc
  rw [hl] at hv
  rw [List.map_congr_left (g := ρ.o) (fun j hj => Lift.clean (hh j hj)),child_list h hi he,hv]
  exact Mountain.total ht.roots.ot

theorem topped_false (h : Ground N (N.take (i+1)) M d) (hi : i < N.length)
    (he : entry N 0 i = d) (ht : Data M x) (hm : M ≠ []) : topped N i = false := by
  have h0 : 0 ∈ roots M := mem_roots.mpr ⟨List.length_pos_iff.mpr hm,Principal.head ⟨M,ht.std.1,ht.std.2⟩⟩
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

theorem payload (h : Ground N (N.take (i+1)) M (d+1)) (hi : i < N.length)
    (he : col N p = (d,r,0)) (hj : col N i = (d+1,r+1,1)) (hp : Place N D p (d+1) i)
    (ht : Data M x) (hc : Cons N ρ) (hv : ρ.v p = natT r) (hprev : Clear N p i ∨ M ≠ [])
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


theorem single (ht : Data M x) (hn : M ≠ []) (ho : isOT (upper x) = true) (d r : Nat) :
    Front d r (box (d+1) r M) [upper x] := by
  refine ⟨Mountain.box_floor _ _ _,by simp [box],rfl,?_⟩
  intro D N i p ρ hw hp he hg hs hc hf
  let L := liftBy (d+1+1) M
  have hq : Port.Start (d+1) r [] := by simp [Port.Start]
  rw [box,← List.append_nil (liftBy (d+1+1) M)] at hw ⊢
  obtain ⟨hj,hm,hw'⟩ := split_marker hw hq
  have hi : i < N.length := by have := hm.size;omega
  have hv : ρ.v p = natT r := by rw [hf _ (.refl _) hg,e1_of_col he]
  have hG := hm.ground rfl rfl (by omega) ht.inv
  obtain ⟨hwv,hx⟩ := payload hG hi he hj hp ht hc hv (.inr hn) ho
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
  have hl : Floor (d+2) L := by
    intro j hj
    simp only [L,lift_shift,TRIO.shiftr01,List.length_map] at hj
    simp [L,lift_shift,TRIO.shiftr01,entry,List.getD_eq_getElem?_getD,hj]
  rw [marker_list hw hl hq hs hp,List.map_cons,hx,List.length_nil,Nat.add_zero]
  refine ⟨hwv,?_,?_⟩
  · have hn : list N p (i+1+L.length) (i+1+L.length) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      have := mem.mp hj;omega
    dsimp [L] at hn
    simp [hn]
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  simp only [List.length_cons,List.length_append,List.length_nil] at hh ⊢
  have := hy _ _ ht' (by omega) hu';omega

theorem box_read (ht : Data M x) (hn : M ≠ []) (ho : isOT (carry k (upper x)) = true) :
    Read 0 0 (chain 1 0 k ++ box 1 0 M) (carry k (upper x)) := by
  refine ⟨_,(single ht hn (isOT_app_right ho) 0 0).extend k,?_⟩
  have h := Mountain.total ho
  rw [carry,summands_app,summands_mulT_eq (x := Ramp.ridge) ⟨_,_,rfl⟩] at h
  exact h

#print axioms box_read
end Ytosk.Inverse.March

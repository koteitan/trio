import Inverse.Staircase
/-! # Evaluation and cofinality at (110)(221) -/
namespace Ytosk.Inverse.Ridge
open T Relation Forest Graft
open Low (part Large)
open Stack (Tree Roots)
open Principal (standard)
variable {P : Mat} {b : T} {ρ : Valn}

def limit (P : Mat) := diag P ++ [(2,2,1)]
def lastArg (b : T) := app b (part (Lift.W))
def ceiling (b : T) := psi z (lastArg b) z

theorem length (P : Mat) : (limit P).length = P.length+2 := by simp [limit,diag_len]

theorem at_base (P : Mat) : col (limit P) P.length = (1,1,0) := by
  rw [limit,diag,List.append_assoc]; exact Blocks.col_right P [(1,1,0),(2,2,1)] 0

theorem at_end (P : Mat) : col (limit P) (P.length+1) = (2,2,1) := by
  rw [← diag_len]; exact Blocks.col_right (diag P) [(2,2,1)] 0

theorem limit_atomic (ha : Atomic P) : Atomic (limit P) := by
  refine ⟨List.length_pos_iff.mp (by rw [length]; omega),?_⟩
  intro i hi hh
  by_cases hl : i < (diag P).length
  · simpa [limit,entry,List.getD_eq_getElem?_getD,List.getElem?_append_left hl] using
      (diag_atomic ha).2 i hi hl
  rw [diag_len] at hl
  rw [length] at hh
  rw [show i = P.length+1 by omega,e0_of_col (at_end P)]; decide

section
variable (ha : Atomic P) (hi : SInvX (limit P))
include ha hi

theorem parents :
    par (limit P) 0 P.length = some 0 ∧ par (limit P) 1 P.length = some 0 ∧
    par (limit P) 0 (P.length+1) = some P.length ∧ par (limit P) 1 (P.length+1) = some P.length := by
  have h0 := hi.e00
  have h1 := hi.r01 _ h0
  have hp : par (limit P) 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col (at_base P),h0]
    exact ⟨List.length_pos_iff.mpr ha.1,by decide,fun j hj h' =>
      (limit_atomic ha).2 _ hj (by rw [length]; omega)⟩
  have he : par (limit P) 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col (at_base P),e0_of_col (at_end P)]
    exact ⟨by omega,by decide,by intro j hj hj'; omega⟩
  refine ⟨hp,by rw [par,hp,climb,if_pos (by rw [h1,e1_of_col (at_base P)]; decide)],he,?_⟩
  rw [par,he,climb,if_pos (by rw [e1_of_col (at_base P),e1_of_col (at_end P)]; decide)]

theorem no_upgrade :
    upg (limit P) P.length = none ∧ upg (limit P) (P.length+1) = none := by
  have hp := parents ha hi
  have hz : par (limit P) 0 0 = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro c hc; have := par_lt _ _ _ _ hc; omega
  constructor
  · rw [upg]
    split
    · rfl
    rw [hp.2.1]
    have hz' : par (limit P) 1 0 = none := by rw [par,hz,climb_none]
    simp [hz',at_end,hi.e00,hp.1,climb,hz,climb_none]
  rw [upg,if_pos (.inr (.inr (length P).symm))]

theorem limit_boundary : Boundary (limit P) P.length := by
  have hp := parents ha hi
  have hn := no_upgrade ha hi
  have hl := length P
  have hh := List.length_pos_iff.mpr ha.1
  refine ⟨hh,by omega,previous hh (e0_of_col (at_base P)) (e2_of_col (at_base P)),?_,?_⟩
  · intro j c hj hl' hu
    rcases show j = P.length ∨ j = P.length+1 by omega with rfl|rfl
    · rw [hn.1] at hu; contradiction
    rw [hn.2] at hu; contradiction
  intro j i hj hh' he
  rcases show j = P.length ∨ j = P.length+1 by omega with rfl|rfl
  · rw [hp.1] at he; exact .inl (Option.some.inj he).symm
  rw [hp.2.2.1] at he; exact .inr (Option.some.inj he).le

theorem limit_kids :
    children (limit P) 0 = children P 0 ++ [P.length] ∧
    children (limit P) P.length = [P.length+1] ∧ children (limit P) (P.length+1) = [] := by
  have hp := parents ha hi
  have hh := List.length_pos_iff.mpr ha.1
  have hl := length P
  refine ⟨?_,?_,?_⟩
  · apply children_eq_of (List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
      fun a h b hb => (List.mem_singleton.mp hb).symm ▸ (mem_children h).2⟩)
    intro j
    rw [List.mem_append,List.mem_singleton,mem_children_iff]
    by_cases hj : j < P.length
    · rw [← par_take _ _ _ hj,limit,diag,List.append_assoc,List.take_left]
      simp [hj,hj.ne]; omega
    by_cases hj' : j < (limit P).length
    · rcases show j = P.length ∨ j = P.length+1 by omega with rfl|rfl
      · simp [hp.1,show P.length < (limit P).length by omega]
      simp [hp.2.2.1,hh.ne']
    simp [hj,hj',show j ≠ P.length by omega]
  · apply children_eq_of (by simp)
    intro j
    rw [List.mem_singleton]
    constructor
    · intro hj
      have := par_lt _ _ _ _ hj.2; omega
    rintro rfl
    exact ⟨by omega,hp.2.2.1⟩
  apply children_eq_of (by simp)
  intro i; simp only [List.not_mem_nil,iff_false]
  intro hj; have := par_lt _ _ _ _ hj.2; omega

theorem counted (ρ : Valn) :
    cnt (limit P) ρ P.length (P.length+1) = ρ.o (P.length+1) := by
  have hu : isUpg (limit P) (P.length+1) ≠ true := by
    simp only [ne_eq,isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨i,hi',hu⟩
    obtain ⟨_,_,_,_,hh⟩ := upg_spec hu
    have hi'' : i ≤ P.length := by
      have := upg_succ_lt hu
      rw [length] at this; omega
    have he : i = P.length := by
      rcases hh with h|⟨h,_⟩
      · omega
      have := h.le; omega
    rw [he,(no_upgrade ha hi).1] at hu; contradiction
  rw [cnt,if_neg (by rw [at_end,bump,e0_of_col (at_base P),e1_of_col (at_base P)]; decide),if_neg (fun h => hu h.1)]

theorem end_value (hc : Cons (limit P) ρ) :
    cnt (limit P) ρ 0 P.length = part (Lift.W) := by
  have hp := parents ha hi
  have hn := no_upgrade ha hi
  have hk := limit_kids ha hi
  have hl := length P
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (limit P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  obtain ⟨ho',hv'⟩ := hc (P.length+1) (by omega)
  rw [vRhs,e1_of_col (at_base P),e2_of_col (at_base P),if_neg (by decide),if_pos rfl,
    hp.2.1,vOpt,hroot,hn.1] at hv
  rw [vRhs,e1_of_col (at_end P),e2_of_col (at_end P),if_neg (by decide),if_neg (by decide),
    hp.2.2.2,vOpt,hv,hk.2.2] at hv'
  rw [Lift.clean (e2_of_col (at_base P)),ho,oRhs,hv,hk.2.1,List.map_singleton,
    counted ha hi,ho',oRhs,hv',hk.2.2]; rfl
end


theorem limit_raw (s : Graft.Seed P b) (h : Large P (Lift.W)) (hs : standard (limit P)) :
    Snoc.arg (limit P) = lastArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := prefix_terms (limit_boundary s.atomic hi)
    (show (limit P).take P.length = P by rw [limit,diag,List.append_assoc,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(limit_kids s.atomic hi).1,List.map_append,he,List.map_singleton,
    end_value s.atomic hi (consistent hs.1 hs.2)]
  exact fold (isOT_app_of s.argOT (by decide : isOT (part (Lift.W)) = true) h)

theorem ceiling_ot (hb : Lift.W ≤ b) (s : Graft.Seed P b) (h : Large P (Lift.W)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, part (Lift.W) ≤ q := by
    rw [← s.normal]
    exact spArg_summands_ge ⟨one,Lift.W,rfl⟩ _ _ s.argOT h (by simp [summands])
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (part (Lift.W)) = true) hh
  have hl : Lift.W < lastArg b := by
    have hx := (app_lt_app_left_iff b).mpr (show z < part (Lift.W) from z_lt_psi _ _ _)
    rw [app_z_right] at hx; exact hb.trans_lt hx
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [lastArg,comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = Lift.W ∨ g = one ∨ g = z := by
    change g ∈ [Lift.W,z,one,z,z] at h'; simp at h'; tauto
  rcases he with rfl|rfl|rfl
  · exact hl
  · exact lt_trans (by decide : one < Lift.W) hl
  exact (z_le _).trans_lt hl

theorem limit_roots (hb : Lift.W ≤ b) (s : Graft.Seed P b) (h : Large P (Lift.W)) (hs : standard (limit P)) :
    Roots (limit P) (ceiling b) := by
  have ht : isOT (Snoc.arg (limit P)) = true := by
    rw [limit_raw s h hs]
    exact isOT_app_of s.argOT (by decide : isOT (part (Lift.W)) = true) h
  have ha := limit_atomic s.atomic
  have hv := Snoc.root_formula ha hs.1 hs.2 ht
  have hy := ceiling_ot hb s h
  rw [limit_raw s h hs,lastArg,spArg_app,s.normal,← sp_eq_spArg,sp_fold _ _ hy] at hv
  unfold ceiling lastArg
  rw [← hv]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hv]; exact hy)



#print axioms limit_roots

theorem limit_cof (b : T) : cof (ceiling b) = .omega := Low.val_cof _ _ rfl

theorem limit_fs (b : T) (n : Nat) :
    fs (ceiling b) (natT n) = Low.val b (Om (natT n)) := by
  have he : fs wT (natT n) = natT n := by
    rw [show fs wT (natT n) = mulT one n from fs_succ_arg z z n]
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (psi z z) ih
  change fs (Low.val b Lift.W) _ = _
  rw [Low.val_fs _ _ rfl,show fs (part Lift.W) (natT n) = part (Om (fs wT (natT n))) from rfl,he]; rfl

theorem increasing (b : T) : StrictMono (fun n => fs (ceiling b) (natT n)) := by
  intro i j hij
  dsimp only
  rw [limit_fs,limit_fs]
  exact Low.val_lt _ (psi_lt_psi.mpr (.inl (Strip.mono hij)))

variable (h : Gaps.High P)
include h

theorem value : evaluate (limit P) = ceiling (Snoc.arg P) :=
  (limit_roots h.large h.base.seed (h.big _) h.next).value h.next.1 h.next.2

theorem exact_step (n : Nat) :
    evaluate (expand (limit P) (n+2)) = fs (evaluate (limit P)) (natT (n+2)) := by
  rw [value h,limit_fs,show limit P = Levels.next P from rfl,Levels.stairs_eq,Levels.stairs_value h]

theorem desc (n : Nat) : evaluate (expand (limit P) n) < evaluate (limit P) := by
  have he : expand (limit P) n = P ++ Levels.stairs n := Levels.stairs_eq P n
  match n with
  | 0 =>
    rw [he,show Levels.stairs 0 = [] from rfl,List.append_nil,value h,h.base.seed.tree.eval]
    have hl := wrap_lt (Snoc.arg P) (z_lt_psi one Lift.W z)
    rw [wrap,app_z_right] at hl; exact hl
  | 1 =>
    have hs : standard (diag P) := Levels.stairs_std h 1
    rw [he,show P ++ Levels.stairs 1 = diag P from rfl,
      (advance h.base.seed hs.1 hs.2).tree.eval,value h]
    exact Low.val_lt _ (z_lt_psi _ _ _)
  | m+2 =>
    rw [exact_step h,value h]
    exact (fs_ot_lt (ceiling_ot h.large h.base.seed (h.big _))
      ⟨isOT_natT _,by rw [limit_cof]; exact ⟨_,rfl⟩⟩).2

theorem bounds : Remaining.At (limit P) := by
  refine ⟨by rw [value h]; exact ceiling_ot h.large h.base.seed (h.big _),?_⟩
  intro n
  refine ⟨n+2,le_rfl,?_,desc h _⟩
  rw [exact_step h,value h]
  exact (increasing _ (by omega : n < n+2)).le

theorem cofinal {t : T} (ht : isOT t = true) (hl : t < evaluate (limit P)) :
    ∃ n, t < evaluate (expand (limit P) n) := by
  obtain ⟨n,hn⟩ := fs_cof_omega _ (bounds h).1 (by rw [value h,limit_cof]) _ ht hl
  obtain ⟨j,_,hj,_⟩ := (bounds h).2 n
  exact ⟨j,hn.trans_le hj⟩

theorem ready {D : trio.State} (hd : D.1 = limit P) (ih : Earlier D) : Snoc.Ready D.1 := by
  have hr := limit_roots h.large h.base.seed (h.big _) h.next
  have hx := value h
  have hn := (limit_atomic h.base.seed.atomic).1
  have he : isOT (Snoc.arg (limit P)) = true := by
    rw [limit_raw h.base.seed (h.big _) h.next]
    exact isOT_arg hr.ot
  rw [← hd] at hr hx hn he
  refine ⟨?_,he⟩
  unfold Certified
  rw [← hx] at hr
  refine .node (fun n => evaluate (expand D.1 n)) D.2.1 D.2.2 hr
    (fun n _ => ih (trio.step D n) (.single ⟨hn,_,rfl⟩)) ?_ ?_
  · intro n _; rw [hd]; exact desc h _
  intro t ht hl
  rw [hd] at hl ⊢
  obtain ⟨n,h'⟩ := cofinal h ht hl
  exact ⟨n,h'.le⟩

#print axioms exact_step
#print axioms bounds
#print axioms desc
#print axioms ready
end Ytosk.Inverse.Ridge

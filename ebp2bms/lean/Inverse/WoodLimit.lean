import Inverse.Resolve

/-! # Closing the (110)(220) interval with nested psi_1 terms -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft
open Low (part Large)
open Stack (Tree Roots)
open Principal (standard)
variable {P : Mat} {b : T} {ρ : Valn}

def limit (P : Mat) := diag P ++ [(2,2,0)]
def lastArg (b : T) := app b (part (Om two))
def ceiling (b : T) := psi z (lastArg b) z

theorem length (P : Mat) : (limit P).length = P.length+2 := by simp [limit,diag_len]

theorem at_base (P : Mat) : col (limit P) P.length = (1,1,0) := by
  rw [limit,diag,List.append_assoc]; exact Blocks.col_right P [(1,1,0),(2,2,0)] 0

theorem at_end (P : Mat) : col (limit P) (P.length+1) = (2,2,0) := by
  rw [← diag_len]; exact Blocks.col_right (diag P) [(2,2,0)] 0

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

theorem end_value (hc : Cons (limit P) ρ) :
    cnt (limit P) ρ 0 P.length = part (Om two) := by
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
  rw [vRhs,e1_of_col (at_end P),e2_of_col (at_end P),if_neg (by decide),if_pos rfl,
    hp.2.2.2,vOpt,hv,hn.2] at hv'
  rw [Lift.clean (e2_of_col (at_base P)),ho,oRhs,hv,hk.2.1,List.map_singleton,
    Lift.clean (e2_of_col (at_end P)),ho',oRhs,hv',hk.2.2]; rfl
end


theorem limit_raw (s : Graft.Seed P b) (h : Large P (Om two)) (hs : standard (limit P)) :
    Snoc.arg (limit P) = lastArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := prefix_terms (limit_boundary s.atomic hi)
    (show (limit P).take P.length = P by rw [limit,diag,List.append_assoc,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(limit_kids s.atomic hi).1,List.map_append,he,List.map_singleton,
    end_value s.atomic hi (consistent hs.1 hs.2)]
  exact fold (isOT_app_of s.argOT (by decide : isOT (part (Om two)) = true) h)

theorem ceiling_ot (hb : Om two ≤ b) (s : Graft.Seed P b) (h : Large P (Om two)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, part (Om two) ≤ q := by
    rw [← s.normal]
    exact spArg_summands_ge ⟨one,Om two,rfl⟩ _ _ s.argOT h (by simp [summands])
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (part (Om two)) = true) hh
  have hl : Om two < lastArg b := by
    have hx := (app_lt_app_left_iff b).mpr (show z < part (Om two) from z_lt_psi _ _ _)
    rw [app_z_right] at hx; exact hb.trans_lt hx
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [lastArg,comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = Om two ∨ g = z := by
    change g ∈ [Om two,z,z,z,z] at h'; simpa using h'
  rcases he with rfl|rfl
  · exact hl
  exact (z_le _).trans_lt hl

theorem limit_roots (hb : Om two ≤ b) (s : Graft.Seed P b) (h : Large P (Om two)) (hs : standard (limit P)) :
    Roots (limit P) (ceiling b) := by
  have ht : isOT (Snoc.arg (limit P)) = true := by
    rw [limit_raw s h hs]
    exact isOT_app_of s.argOT (by decide : isOT (part (Om two)) = true) h
  have ha := limit_atomic s.atomic
  have hv := Snoc.root_formula ha hs.1 hs.2 ht
  have hy := ceiling_ot hb s h
  rw [limit_raw s h hs,lastArg,spArg_app,s.normal,← sp_eq_spArg,sp_fold _ _ hy] at hv
  unfold ceiling lastArg
  rw [← hv]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hv]; exact hy)


def branch (d n : Nat) : Mat := (List.range n).map (fun j => (d+j,1,0))
def height (n : Nat) : T := Low.part^[n] z

theorem branch_succ (d n : Nat) : branch d (n+1) = (d,1,0)::branch (d+1) n := by
  simp [branch,List.range_succ_eq_map,Function.comp_def,Nat.add_left_comm,
    Nat.add_comm]

theorem branch_word (d n : Nat) : Word d (branch d n) (height n) := by
  induction n generalizing d with
  | zero => exact Word.nil _
  | succ n ih =>
    rw [branch_succ,height,Function.iterate_succ_apply']
    exact (ih (d+1)).single

theorem limit_expand (P : Mat) (n : Nat) : expand (limit P) n = P ++ branch 1 n := by
  have hl := length P
  have hc := at_end P
  have he : (limit P).length-1 = P.length+1 := by omega
  have ht : TRIO.srow (limit P) ((limit P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col hc,e1_of_col hc]; rfl
  have hp : par (limit P) (TRIO.srow (limit P) ((limit P).length-1)) ((limit P).length-1) =
      some P.length := by
    rw [ht,he,← diag_len]
    exact Sibling.last_parent_one _ _ (by decide) (by decide)
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hc] at this; contradiction) hp, ht,he]
  have hh (k : Nat) : TRIO.gcopy (limit P) P.length 1 1 0 k = [(1+k,1,0)] := by
    simp [TRIO.gcopy,← entry_eq,e0_of_col (at_base P),e1_of_col (at_base P),
      e2_of_col (at_base P)]
  have hx : (limit P).take P.length = P := by rw [limit,diag,List.append_assoc,List.take_left]
  simp [← entry_eq,e0_of_col hc,e0_of_col (at_base P),TRIO.gexp,hx,TRIO.gcopies,hh,branch]
  induction List.range n with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem part_fs (n : Nat) : fs (part (Om two)) (natT n) = height (n+1) := by
  have hg (k : Nat) : gam one (Om two) k = height k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [gam,ih,height,height,Function.iterate_succ_apply']; rfl
  rw [part,fs_psi_diag (by decide) (show cof (Om two) = .big one from rfl) (by decide),hg,
    height,height,Function.iterate_succ_apply']; rfl

theorem limit_cof (b : T) : cof (ceiling b) = .omega := Low.val_cof _ _ rfl

theorem limit_fs_eq (b : T) (n : Nat) :
    fs (ceiling b) (natT n) = psi z (app b (height (n+1))) z := by
  change fs (Low.val b (Om two)) _ = _
  rw [Low.val_fs _ _ rfl,part_fs]

theorem limit_tree (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hb : Om two ≤ b) (h : Large P (Om two)) (hs : standard (limit P)) :
    Tree (limit P) (ceiling b) := by
  have hr := limit_roots hb s h hs
  have hx (n : Nat) := fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩
  refine .node (fun n => psi z (app b (height n)) z) hs.1 hs.2 hr ?_ ?_ ?_
  · intro n _
    dsimp only
    cases n with
    | zero => rw [limit_expand,show branch 1 0 = [] from rfl,List.append_nil,
        show height 0 = z from rfl,app_z_right]; exact s.tree
    | succ n =>
      exact resolve (D := ⟨_,.exp (n+1) hs.1,expand_ne_SRO hs.1 _⟩) s he
        ⟨_,_,branch_word 1 (n+1),limit_expand P (n+1),rfl⟩
        (by rw [← limit_fs_eq]; exact (hx n).1)
  · intro n _
    dsimp only
    cases n with
    | zero =>
      rw [show height 0 = z from rfl,app_z_right]
      exact wrap_lt b (show z < part (Om two) from z_lt_psi _ _ _) |>
        fun hv => by simpa [wrap,ceiling,lastArg] using hv
    | succ n => rw [← limit_fs_eq]; exact (hx n).2
  intro y hy hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot (limit_cof b) _ hy hl
  rw [limit_fs_eq] at hn
  exact ⟨n+1,hn.le⟩

#print axioms limit_tree
end Ytosk.Inverse.Woods

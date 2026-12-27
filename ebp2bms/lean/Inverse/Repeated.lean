import Inverse.Groups

/-! # A suffix ending at a zero column duplicates its (211) parent -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open Stack (Tree)
variable {M N P : Mat} {k n : Nat} {ρ : Valn} {x y : T}

def reps (x : T) (n : Nat) := argument (List.replicate n x)

theorem rep_formula (hx : isOT x = true) (n : Nat) :
    ∃ i, n+1 ≤ i ∧ reps x (n+1) = mulT (omega x) i := by
  obtain ⟨a,b,he,_⟩ := omega_succ_form hx
  have hs : Single (omega x) := ⟨isOT_omega hx,a,b,he⟩
  rw [reps,argument,List.map_replicate]
  rcases (z_le x).eq_or_lt with rfl|h
  · exact ⟨n+2,by omega,by rw [← sumN_replicate hs,List.replicate_succ (n := n+1)]; rfl⟩
  have hp : one < omega x := omega_lt_omega (x := z) rfl hx h
  exact ⟨n+1,le_rfl,by rw [← sumN_replicate hs,List.replicate_succ,sumN_one_cons_gt hs hp]⟩

theorem rep_bound (hx : isOT x = true) (n : Nat) :
    isOT (reps x (n+1)) = true ∧ z < reps x (n+1) ∧ reps x (n+1) < omega (app x one) := by
  obtain ⟨i,hi,he⟩ := rep_formula hx n
  obtain ⟨a,b,ha,hb⟩ := omega_succ_form hx
  have ho : isOT (omega (app x one)) = true := isOT_omega (isOT_succ hx)
  rw [hb] at ho
  have hv := fs_ot_lt ho ⟨isOT_natT i,by rw [cof_succ_arg]; exact ⟨i,rfl⟩⟩
  rw [fs_succ_arg,← ha,← he,← hb] at hv
  refine ⟨hv.1,?_,hv.2⟩
  have hm : StrictMono (mulT (omega x)) := strictMono_nat_of_lt_succ (mulT_lt_succ ⟨_,_,ha⟩)
  rw [he]
  exact hm (show 0 < i by omega)

theorem rep_above (hx : isOT x = true) (hy : isOT y = true) (hl : y < omega (app x one))
    (n : Nat) : ∃ m, n ≤ m ∧ y < reps x (m+1) := by
  obtain ⟨a,b,ha,hb⟩ := omega_succ_form hx
  have ho : isOT (omega (app x one)) = true := isOT_omega (isOT_succ hx)
  rw [hb] at ho hl
  obtain ⟨i,hi⟩ := fs_cof_omega _ ho (cof_succ_arg _ _) _ hy hl
  rw [fs_succ_arg,← ha] at hi
  obtain ⟨j,hj,he⟩ := rep_formula hx (n+i)
  have hm : StrictMono (mulT (omega x)) := strictMono_nat_of_lt_succ (mulT_lt_succ ⟨_,_,ha⟩)
  exact ⟨n+i,by omega,he.symm ▸ hi.trans (hm (by omega : i < j))⟩

theorem positive_q (hx : isOT x = true) (hl : x < top k) (hp : z < x) :
    Continuity.q x = omega (omega x) := by
  have hh : one < omega x := omega_lt_omega (x := z) rfl hx hp
  obtain ⟨b,hb⟩ := Logarithm.omega_shape hx (Continuity.countable hl)
  rw [hb] at hh
  rw [Continuity.q,hb,Continuity.absorb hh]

theorem seed (hx : isOT x = true) (hl : app x one < top k) (n : Nat) :
    Continuity.Seed k (omega (reps x (n+1))) ∧
    omega (reps x (n+1)) < Continuity.q (app x one) := by
  have ho : isOT (app x one) = true := isOT_succ hx
  have hp : z < app x one := (z_le _).trans_lt (lt_succ_self x)
  obtain ⟨hr,hp',hb⟩ := rep_bound hx n
  have he := omega_lt_omega hr (isOT_omega ho) hb
  rw [← positive_q ho hl hp] at he
  have hc := Continuity.countable (hb.trans (Continuity.omega_bound ho hl))
  exact ⟨Continuity.seed (isOT_omega hr) (omega_lt_omega (x := z) rfl hr hp')
    (he.trans (Continuity.q_bound ho hl)) (Logarithm.omega_shape hr hc),he⟩

theorem same_copy (P M : Mat) (j : Nat) :
    TRIO.gcopy (P ++ M ++ [(3,0,0)]) P.length M.length 0 0 j = M := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
    ite_self,Nat.add_zero,← entry_eq,← col_eq_entries]
  rw [← col_take _ (show P.length+i < (P++M).length by simp; omega),List.take_left,
    Blocks.col_right]
  simp [col,List.getD_eq_getElem?_getD,hi]

theorem repeat_step (P M : Mat) (x : T) (n : Nat) :
    expand (P ++ piece M ++ [(3,0,0)]) n = P ++ pieces (List.replicate n (M,x)) := by
  let R := P ++ piece M
  let N := R ++ [(3,0,0)]
  have hl : R.length = P.length+1+M.length := by simp [R,piece,TRIO.shiftr01]; omega
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (3,0,0) := Blocks.col_right R [(3,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have he : R = section3 (P ++ [(2,1,1)]) M := mark ..
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : P.length < R.length),show N.take R.length = R from List.take_left]
      have hv : col R P.length = (2,1,1) := Blocks.col_right P (piece M) 0
      rw [e0_of_col hv]; decide
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left,he]
    have hq : (P ++ [(2,1,1)]).length = P.length+1 := by simp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : (P ++ [(2,1,1)]).length ≤ i)
    rw [row _ (by omega)]; omega
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take P.length = P := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-P.length = (piece M).length := by
    rw [hu,show R.length = P.length+(piece M).length from List.length_append]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies,pieces]
  have hd (j : Nat) : TRIO.gcopy N P.length (piece M).length 0 0 j = piece M := same_copy P _ _
  simp only [hd,List.flatMap_replicate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.replicate_succ',List.flatten_append,
      ← List.append_assoc,← List.append_assoc,ih]
    rfl

theorem expand_push (k : Nat) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (x : T) (n : Nat) :
    expand (push k M) n = chain k (List.replicate n (expand M 1,x)) := by
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have he : push k M = stem k ++ piece (expand M 1) ++ [(3,0,0)] := by
    rw [Peel.form,chunk_eq]
    conv_lhs => rw [hd]
    simp [TRIO.shiftr01,piece,List.append_assoc]
  rw [he,repeat_step _ _ x,chain]

theorem successor (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) :
    x = app (evaluate (expand M 1)) one := by
  have ht' := (ht.child hm 1).1
  apply val_zero_last hm hz (Tower.val ht) _ ht'.data.2.2.ot
  have hh := Tower.val ht'
  simpa only [expand_one] using hh

theorem child (ht : Tree M x) (hl : x < top k) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (hs : Std (push k M)) (n : Nat) :
    evaluate (expand (push k M) (n+1)) = F k (omega (reps (evaluate (expand M 1)) (n+1))) := by
  have ht' := (ht.child hm 1).1
  have he := successor ht hm hz
  have hd := (seed ht'.data.2.2.ot (he ▸ hl : app (evaluate (expand M 1)) one < top k) n).1
  let L := List.replicate (n+1) (expand M 1,evaluate (expand M 1))
  have hn : L ≠ [] := by simp [L]
  have hv : Sound L := by
    intro p hp
    rw [(List.mem_replicate.mp hp).2]
    exact ht'
  have hh : level (L.map Prod.snd) = omega (reps (evaluate (expand M 1)) (n+1)) := by
    simp only [L,List.map_replicate,level,reps]
  rw [← hh]
  exact (data (expand_push k hm hz _ _) hn hv (hh.symm ▸ hd) (.exp _ hs) (expand_ne_SRO hs _)).2.2

theorem bound (ht : Tree M x) (hl : x < top k) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (hs : Std (push k M)) (hn : push k M ≠ SRO) :
    Remaining.At (push k M) := by
  have ht' := (ht.child hm 1).1
  have hx := ht.data.2.2.ot
  have hc := Continuity.limit hx hl
  have hv := Continuity.q_seed hx hl
  have he := (Continuity.data ht hl hs hn).2.2
  refine ⟨he.symm ▸ hv.outer,?_⟩
  intro i
  have hf := fs_ot_lt hv.single.1 ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  have hp : z < x := (z_le _).trans_lt (ht.child hm 1).2
  have hh := hf.2.trans_eq (positive_q hx hl hp)
  have hp' : z < omega x :=
    (z_le _).trans_lt (omega_lt_omega (x := z) rfl hx hp)
  obtain ⟨u,hu,hu',hg⟩ := Continuity.threshold (isOT_omega hx)
    (Continuity.omega_bound hx hl) hp' hf.1 hh
  have hy := successor ht hm hz
  have ho := ht'.data.2.2.ot
  rw [hy] at hu'
  obtain ⟨m,hm',hb⟩ := rep_above ho hu hu' (i+1)
  have hr := rep_bound ho m
  have hs' := seed ho (hy ▸ hl : app (evaluate (expand M 1)) one < top k) m
  have hh' := hr.2.2
  rw [← hy] at hs' hh'
  refine ⟨m+1,by omega,?_⟩
  rw [he,child ht hl hm hz hs,Fixed.continuous hc]
  exact ⟨(F_lt _ (hg _ hr.1 (hh'.trans (Continuity.omega_bound hx hl)) hb)).le,F_lt _ hs'.2⟩

variable {D : trio.State}

theorem ready (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) (hm : M ≠ [])
    (ih : Earlier D) : Snoc.Ready D.1 := by
  by_cases he : col M (M.length-1) = (0,0,0)
  · obtain ⟨ht,hl⟩ := Continuity.earlier hd hz hm ih
    have hs := D.2
    rw [hd] at hs
    exact Continuity.certify_push hd ih ht hl (bound ht hl hm he hs.1 hs.2)
  exact Continuity.ready hd hz hm he ih

def Reducible (M : Mat) := ∃ k P, M = push k P ∧ col P 0 = (0,0,0)

theorem complete_of_core (h : ∀ D : trio.State, Earlier D → Limit.Core D →
    (∀ k, D ≠ A k) → ¬ Reducible D.1 → Snoc.Ready D.1) : Complete := by
  apply Third.complete_of_core
  intro D ih hc ha hb
  by_cases he : Reducible D.1
  · obtain ⟨k,P,hP,hz⟩ := he
    by_cases hn : P = []
    · subst P
      exact (hb k 0 (Subtype.ext (by rw [hP,B_succ,B_zero]))).elim
    exact ready hP hz hn ih
  exact h D ih hc ha he

#print axioms expand_push
#print axioms child
#print axioms bound
#print axioms ready
#print axioms complete_of_core
end Ytosk.Inverse.Groups

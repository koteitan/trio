import Inverse.Low

/-! # Expansion and the corresponding fundamental sequences at a (110) block -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft
open Stack (Tree Roots)
variable {P M : Mat} {x y b : T} {i n : Nat}

def series (P M : Mat) (n : Nat) := P ++ (List.range n).flatMap (fun _ => block M)
def arg (b x : T) (n : Nat) := app b (mulT (part x) n)

theorem series_succ (P M : Mat) (n : Nat) : series P M (n+1) = put (series P M n) M := by
  simp [series,form,List.range_succ,List.append_assoc]

theorem arg_succ (b x : T) (n : Nat) : arg b x (n+1) = app (arg b x n) (part x) := by
  unfold arg
  rw [app_assoc]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    change app (part x) (mulT (part x) (n+1)) =
      app (app (part x) (mulT (part x) n)) (part x)
    rw [app_assoc,ih]

theorem move (P : Mat) (h : Third.Moves M) (n : Nat) :
    expand (put P M) n = put P (expand M n) := by
  obtain ⟨h',e⟩ := h.graft_step (P := [])
  change expand (graft (diag P) (graft [] M)) n = graft (diag P) (graft [] (expand M n))
  rw [h'.graft_step.2,e]

theorem same_copy (P M : Mat) (j : Nat) :
    TRIO.gcopy (P ++ M ++ [(2,0,0)]) P.length M.length 0 0 j = M := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
    ite_self,Nat.add_zero,← entry_eq,← col_eq_entries]
  rw [← col_take _ (show P.length+i < (P++M).length by simp; omega),List.take_left,
    Blocks.col_right]
  simp [col,List.getD_eq_getElem?_getD,hi]

theorem repeat_step (P M : Mat) (n : Nat) :
    expand (put P M ++ [(2,0,0)]) n = series P M n := by
  let R := put P M
  let N := R ++ [(2,0,0)]
  have hl : R.length = P.length+1+M.length := len _ _
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (2,0,0) := Blocks.col_right R [(2,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : P.length < R.length),
        show N.take R.length = R from List.take_left,e0_of_col (start P M)]; decide
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [row _ (by omega)]; omega
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take P.length = P := by simp [N,R,form,List.append_assoc]
  have hh' : N.length-1-P.length = (block M).length := by
    rw [hu,show R.length = P.length+(block M).length by rw [show R = _ from form P M,List.length_append]]
    omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies,series]
  have hd (j : Nat) : TRIO.gcopy N P.length (block M).length 0 0 j = block M := by
    unfold N R; rw [form]; exact same_copy P _ _
  simp only [hd]

theorem duplicate (P : Mat) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (put P M) n = series P (expand M 1) n := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have he : put P M = put P (expand M 1) ++ [(2,0,0)] := by
    conv_lhs => rw [hd]
    simp [form,block,TRIO.shiftr01,List.append_assoc]
  rw [he,repeat_step]

theorem part_lt (h : x < y) : part x < part y :=
  psi_lt_psi.mpr (.inr (.inl ⟨rfl,h⟩))

theorem val_lt (b : T) (h : x < y) : val b x < val b y := wrap_lt b (part_lt h)

theorem val_le (b : T) (h : x ≤ y) : val b x ≤ val b y :=
  h.elim (fun e => (val_lt b e).le) (fun e => le_of_eq (congrArg (val b) e))

theorem val_cof (b x : T) (hc : cof (part x) = .omega) : cof (val b x) = .omega := by
  have hn : part x ≠ z := by intro h; contradiction
  have he : isSucc (app b (part x)) = false := by rw [isSucc_app _ hn]; rfl
  rw [val,cof,if_neg (fun h => hn (app_eq_z h).2),if_neg (by rw [he]; decide),
    cof_app _ hn,hc]

theorem val_fs (b x : T) (hc : cof (part x) = .omega) (n : Nat) :
    fs (val b x) (natT n) = psi z (app b (fs (part x) (natT n))) z := by
  have hn : part x ≠ z := by intro h; contradiction
  have he : isSucc (app b (part x)) = false := by rw [isSucc_app _ hn]; rfl
  rw [val,fs,if_neg (fun h => hn (app_eq_z h).2),if_neg (by rw [he]; decide),
    cof_app _ hn,hc]
  simp only [fs_app _ hn]

theorem succ_fs (b x : T) (n : Nat) :
    fs (val b (app x one)) (natT n) = psi z (arg b x n) z := by
  rw [val_fs _ _ (cof_succ_arg _ _),part,fs_succ_arg]; rfl

theorem limit_fs (b : T) (hn : x ≠ z) (hc : cof x = .omega) (n : Nat) :
    cof (val b x) = .omega ∧ fs (val b x) (natT n) = val b (fs x (natT n)) := by
  have hs : isSucc x = false :=
    Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [hc] at this; contradiction)
  have hh : cof (part x) = .omega := by rw [part,cof,if_neg hn,if_neg (by rw [hs]; simp),hc]
  refine ⟨val_cof b x hh,?_⟩
  rw [val_fs _ _ hh,part,fs,if_neg hn,if_neg (by rw [hs]; simp),hc]; rfl

#print axioms duplicate
#print axioms limit_fs
end Ytosk.Inverse.Low

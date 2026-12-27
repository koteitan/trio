import Inverse.OmegaSteps

/-! # The columns encountered when the last entry of a row is lowered -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Mountain (upper upper_ge)
variable {m j : Nat}

def base (n : Nat) : Mat := [(0,0,0),(1,1,1)] ++ rail 2 1 n
def cap (n i r : Nat) := base n ++ [(i+2,r,0)]
def tailArg (m r : Nat) := app (tower wT z m) (Om (natT r))
def result (m i r : Nat) := psi z (tower wT (tailArg m r) (i+1)) z

theorem small (hr : r ≤ 1) : Om (natT r) < Lift.W := by interval_cases r <;> decide

theorem plain (m : Nat) : isOT (psi z (tower wT z (m+1)) z) = true := by
  cases m with
  | zero => decide
  | succ m => exact (step_gap (next omegaIndex) omegaIndex rfl m).ot

theorem tail_gt (m r : Nat) : tower wT z m < tailArg m r := by
  simpa [tailArg] using (app_lt_app_left_iff (tower wT z m)).mpr (z_lt_psi (natT r) z z)

theorem tail_gap (m : Nat) (hr : r ≤ 1) : Gap wT (tailArg m r) ∧ tailArg m r < upper (tailArg m r) := by
  cases m with
  | zero => interval_cases r <;> exact ⟨⟨by decide,by decide⟩,by decide⟩
  | succ m =>
    have hg : Gap wT (tower wT z (m+1)) := step_gap (next omegaIndex) omegaIndex rfl m
    have hu := (isOT_psi_iff.mp hg.ot).2.1
    have hq := (isOT_psi_iff.mp hu).2.1
    have hs : isOT (Om (natT r)) = true := Markers.tw_ot (isOT_natT _) 1
    have ht : isOT (tailArg (m+1) r) = true := isOT_app_of hq hs (by
      intro q h
      have he : q = tower wT z (m+1) := List.mem_singleton.mp h
      rw [he];exact (small hr).le.trans (upper_ge _))
    have he : upper (tower wT z (m+1)) < upper (tailArg (m+1) r) :=
      psi_lt_psi.mpr (.inr (.inl ⟨rfl,tail_gt _ _⟩))
    have hl : tailArg (m+1) r < upper (tailArg (m+1) r) :=
      psi_lt_psi.mpr (.inr (.inl ⟨rfl,(tower_lt _ m).trans (tail_gt _ _)⟩))
    have hc (t : T) (h : t ∈ comps z (tailArg (m+1) r)) : t < upper (tailArg (m+1) r) := by
      rw [tailArg,comps_app] at h
      rcases List.mem_append.mp h with h|h
      · apply lt_trans _ he
        apply comps_lt hg.ot
        rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      have hh : ∀ t ∈ comps z (Om (natT r)), t < Lift.W := by interval_cases r <;> decide
      exact (hh t h).trans_le (upper_ge _)
    have hw : isOT (upper (tailArg (m+1) r)) = true :=
      isOT_psi_iff.mpr ⟨by decide,ht,rfl,z_le _,by
        intro t h
        rw [tailArg,comps_app,comps_nil_of_lt_Om hs (small hr),List.append_nil] at h
        exact (comps_lt hu _ h).trans (tail_gt _ _)⟩
    refine ⟨⟨isOT_psi_iff.mpr ⟨rfl,hw,rfl,z_le _,?_⟩,(z_le _).trans_lt (tail_gt _ _)⟩,hl⟩
    intro t h
    rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact hl
    rcases List.mem_append.mp h with h|h
    · exact hc _ h
    apply lt_trans _ he
    apply comps_lt hg.ot
    rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem result_ot (m i : Nat) (hr : r ≤ 1) : isOT (result m i r) = true :=
  ((tail_gap m hr).1.iterate (tail_gap m hr).2 i).ot

theorem result_gt (m i r : Nat) : term wT (m+i) < result m i r := by
  have h (i : Nat) : tower wT z (m+i) < tower wT (tailArg m r) i := by
    induction i with
    | zero => exact tail_gt m r
    | succ i ih => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih⟩))
  exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inr (.inl ⟨rfl,h i⟩))⟩))

@[simp] theorem len (n : Nat) : (base n).length = n+2 := by simp [base]
@[simp] theorem cap_len (n i r : Nat) : (cap n i r).length = n+3 := by simp [cap]
theorem append (n : Nat) : base (n+1) = cap n n 1 := by
  rw [base,rail_append,← List.append_assoc,Nat.add_comm 2 n];rfl

theorem last_col (n i r : Nat) : col (cap n i r) (n+2) = (i+2,r,0) := by
  rw [← len];exact Blocks.col_right _ _ 0

theorem spine (hj : j ≤ n) (i r : Nat) : col (cap n i r) (j+1) = (j+1,1,if j = 0 then 1 else 0) := by
  rw [cap,← col_take _ (by simp;omega : j+1 < (base n).length),List.take_left]
  cases j with
  | zero => rfl
  | succ j =>
    rw [base,show j+1+1 = [(0,0,0),(1,1,1)].length+j by simp;omega,Blocks.col_right,rail_col hj]
    simp


theorem depth (hj : j ≤ n+1) (i r : Nat) : entry (cap n i r) 0 j = j := by
  cases j with
  | zero => rfl
  | succ j => exact e0_of_col (spine (Nat.le_of_succ_le_succ hj) i r)

theorem north (hj : j ≤ n) (i r : Nat) : par (cap n i r) 0 (j+1) = some j := by
  rw [par0_spec,depth (by omega),depth (by omega)]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem one_parent (hj : j ≤ n) (i r : Nat) : par (cap n i r) 1 (j+1) = some 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [par,north hj,climb,e1_of_col (spine hj i r),e1_of_col (spine (by omega : j ≤ n) i r),
      if_neg (by simp)]
    have h := ih (by omega)
    rw [par,e1_of_col (spine (by omega : j ≤ n) i r)] at h
    exact h

theorem last_par (hi : i ≤ n) (r : Nat) : par (cap n i r) 0 (n+2) = some (i+1) := by
  rw [par0_spec,e0_of_col (last_col _ _ _),depth (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro j hj hl
  rw [depth (by omega)];omega

theorem last_one (hi : i ≤ n) : par (cap n i 1) 1 (n+2) = some 0 := by
  let M := cap n i 1
  have hc := last_col n i 1
  rw [par,last_par hi,climb,e1_of_col hc,e1_of_col (spine hi i 1),if_neg (by simp)]
  have hu : ∀ j ≤ n, climb (par M 0) (fun k => decide (entry M 1 k < 1)) (n-i+j+2)
      (par M 0 (j+1)) = some 0 := by
    intro j hj
    induction j with
    | zero => rw [show par M 0 1 = some 0 from rfl,climb,if_pos (by rfl)]
    | succ j ih =>
      rw [show par M 0 (j+1+1) = some (j+1) from north hj _ _,climb,
        if_neg (by simp [show entry M 1 (j+1) = 1 from e1_of_col (spine (by omega : j ≤ n) _ _)])]
      rw [show n-i+(j+1)+1 = n-i+j+2 by omega]
      exact ih (by omega)
  exact (show n-i+i+2 = n+2 by omega) ▸ hu i hi

theorem upgrade (hj : j ≤ n) (hp : 0 < j) (i r : Nat) : upg (cap n i r) (j+1) = some 1 := by
  let M := cap n i r
  have hh : 1 < entry M 0 (j+2) ∧ entry M 2 (j+2) = 0 := by
    rcases hj.eq_or_lt with rfl|h
    · exact ⟨by rw [show M = cap j i r from rfl,e0_of_col (last_col _ _ _)];omega,e2_of_col (last_col _ _ _)⟩
    exact ⟨by unfold M;rw [depth (by omega)];omega,by unfold M;rw [e2_of_col (spine h _ _)];simp⟩
  have he (l : Nat) (hl : l ≤ j) (hl' : 0 < l) :
      col M (l+1) = (l+1,1,0) := by simpa [hl'.ne'] using spine (hl.trans hj) i r
  rw [upg,e1_of_col (he _ le_rfl hp),e2_of_col (he _ le_rfl hp),if_neg (by simp;omega),one_parent hj]
  change (if _ ∧ col M (j+2) = (1,1,1) then _ else _) = _
  rw [if_neg (fun h => by have := e2_of_col h.2;have := hh.2;omega)]
  have H (l : Nat) (hl : l ≤ j) :
      climb (par M 0) (fun q => decide (par M 1 q = some 0 ∧ col M q = (1,1,1) ∧
        entry M 0 q < entry M 0 (j+2))) (l+3) (some (l+1)) = some 1 := by
    induction l with
    | zero =>
      rw [climb,if_pos (by rw [decide_eq_true_eq];exact ⟨rfl,rfl,hh.1⟩)]
    | succ l ih =>
      rw [climb,if_neg (by simp [he _ hl (by omega)]),
        show par M 0 (l+1+1) = some (l+1) from north (hl.trans hj) _ _]
      exact ih (by omega)
  rw [north hj]
  cases j with
  | zero => omega
  | succ j => exact H j (by omega)

theorem kids (hi : i ≤ n) (r : Nat) (hj : j ≤ n+1) :
    children (cap n i r) j = (if j ≤ n then [j+1] else []) ++ (if j = i+1 then [n+2] else []) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (by split <;> split <;> simp;omega)
  intro u
  rw [mem_children_iff,cap_len,List.mem_append]
  by_cases hu : u = 0
  · subst u
    split <;> split <;> simp [par,prev,climb]
  by_cases he : u < n+2
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
    rw [north (by omega : u ≤ n)]
    split <;> split <;> simp <;> omega
  by_cases he' : u = n+2
  · subst u
    rw [last_par hi]
    split <;> split <;> simp <;> omega
  split <;> split <;> simp <;> omega

theorem tip (hi : i ≤ n) (hr : r ≤ 1) (hc : Cons (cap n i r) ρ) :
    ρ.o (n+2) = Om (natT r) := by
  have hv : ρ.v 0 = z := by
    rw [(hc _ (by simp : 0 < (cap n i r).length)).2,vRhs,if_pos (show entry (cap n i r) 1 0 = 0 from rfl)]
  have hs : ρ.v (n+2) = natT r := by
    rw [(hc _ (by simp : n+2 < (cap n i r).length)).2,vRhs,e1_of_col (last_col _ _ _)]
    interval_cases r
    · rfl
    rw [if_neg (by decide),e2_of_col (last_col _ _ _),if_pos rfl,last_one hi,vOpt,hv,upg,
      if_pos (.inr (.inr (cap_len _ _ _).symm))]
    rfl
  have hk : children (cap n i r) (n+2) = [] := by
    apply children_eq_of (by simp)
    intro u
    simp only [List.not_mem_nil,iff_false,cap_len]
    rintro ⟨h,hp⟩
    have := par_lt _ _ _ _ hp
    omega
  rw [(hc _ (by simp : n+2 < (cap n i r).length)).1,oRhs,hs,hk,List.map_nil,sumN_nil]
  exact sf_ot (Markers.tw_ot (isOT_natT _) 1)

theorem upgraded (hi : i ≤ n) (hc : Cons (cap n i r) ρ) (hj : j ≤ n) : ρ.v (j+1) = wT := by
  have hv : ρ.v 0 = z := by rw [(hc _ (by simp : 0 < (cap n i r).length)).2,vRhs,if_pos (show entry (cap n i r) 1 0 = 0 from rfl)]
  have hw : ρ.v 1 = wT := by
    rw [(hc _ (by simp : 1 < (cap n i r).length)).2,vRhs,show entry (cap n i r) 1 1 = 1 from rfl,show entry (cap n i r) 2 1 = 1 from rfl,if_neg (show ¬ (1:Nat) = 0 by decide),if_neg (show ¬ (1:Nat) = 0 by decide),
      one_parent (Nat.zero_le n),vOpt,hv,kids hi r (by omega : 1 ≤ n+1)]
    have he (u : Nat) (hu : 2 ≤ u) (hu' : u ≤ n+2) : bumpTerm (cap n i r) ρ 1 u = z := by
      have hc' : entry (cap n i r) 2 u = 0 := by
        by_cases h : u = n+2
        · rw [h];exact e2_of_col (last_col _ _ _)
        obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        rw [e2_of_col (spine (by omega : u ≤ n) _ _),if_neg (by omega)]
      rw [bumpTerm,if_neg (by intro h;have := e2_of_col h;rw [hc'] at this;contradiction)]
    split <;> split <;> simp only [List.append_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      he 2 (by omega) (by omega),he (n+2) (by omega) le_rfl] <;> rfl
  by_cases he : j = 0
  · subst j;exact hw
  rw [(hc _ (by simp;omega : j+1 < (cap n i r).length)).2,vRhs,e1_of_col (spine hj _ _),
    e2_of_col (spine hj _ _),if_neg he,if_neg (by decide),if_pos rfl,one_parent hj,vOpt,hv,upgrade hj (by omega)]
  simp only [hw];rfl

theorem clean (hj : j ≤ n) :
    cnt (cap n i r) ρ (j+1) (j+2) = ρ.o (j+2) := by
  by_cases h : j = n
  · subst j;exact Lift.clean (e2_of_col (last_col _ _ _))
  apply Lift.clean
  rw [e2_of_col (spine (by omega : j+1 ≤ n) i r)]
  simp

theorem bottom (hi : i ≤ n) (hr : r ≤ 1) (hc : Cons (cap n i r) ρ) :
    ρ.o (i+1) = upper (tailArg (n-i) r) := by
  have hu (j l : Nat) (hj : i < j) (hl : j+l = n) :
      ρ.o (j+1) = tower wT z (l+1) := by
    induction l generalizing j with
    | zero =>
      rw [(hc _ (by simp;omega : j+1 < (cap n i r).length)).1,oRhs,upgraded hi hc (by omega),
        kids hi _ (by omega : j+1 ≤ n+1),if_neg (by omega),if_neg (by omega)]
      rfl
    | succ l ih =>
      have h := (isOT_psi_iff.mp (plain (l+1))).2.1
      rw [(hc _ (by simp;omega : j+1 < (cap n i r).length)).1,oRhs,upgraded hi hc (by omega),
        kids hi _ (by omega : j+1 ≤ n+1),if_pos (by omega),if_neg (by omega),List.append_nil,
        List.map_singleton,clean (by omega),ih (j+1) (by omega) (by omega),
        sumN_single (isOT_psi_iff.mp h).2.1]
      exact sf_ot h
  have hh := (isOT_psi_iff.mp (tail_gap (n-i) hr).1.ot).2.1
  rw [(hc _ (by simp;omega : i+1 < (cap n i r).length)).1,oRhs,upgraded hi hc hi,
        kids hi _ (by omega : i+1 ≤ n+1),if_pos rfl,List.map_append,List.map_singleton,
        Lift.clean (e2_of_col (last_col _ _ _)),tip hi hr hc,sumN_snoc]
  have he : sumN ((if i+1 ≤ n then [i+1+1] else []).map (cnt (cap n i r) ρ (i+1))) = tower wT z (n-i) := by
    split
    · rw [List.map_singleton,clean hi,hu (i+1) (n-i-1) (by omega) (by omega),
        show n-i-1+1 = n-i by omega]
      exact sumN_single (isOT_app_left (isOT_psi_iff.mp hh).2.1)
    rw [List.map_nil,sumN_nil,show n-i = 0 by omega];rfl
  have ht : isOT (app (tower wT z (n-i)) (Om (natT r))) = true := (isOT_psi_iff.mp hh).2.1
  rw [he,add_eq_app ht,sf_ot ht]
  exact sf_ot hh

theorem cap_eval (hi : i ≤ n) (hr : r ≤ 1) (hs : Principal.standard (cap n i r)) :
    evaluate (cap n i r) = result (n-i) i r := by
  let M := cap n i r
  let ρ := valuation M
  have hc : Cons M ρ := consistent hs.1 hs.2
  have hu (l j : Nat) (hj : j+l = i) : ρ.o (j+1) = tower wT (tailArg (n-i) r) (l+1) := by
    induction l generalizing j with
    | zero => exact (show j = i by omega).symm ▸ bottom hi hr hc
    | succ l ih =>
      have h := (isOT_psi_iff.mp (result_ot (n-i) (l+1) hr)).2.1
      have hc' : Cons (cap n i r) ρ := hc
      rw [(hc' _ (by simp;omega : j+1 < (cap n i r).length)).1,oRhs,upgraded hi hc' (by omega),
        kids hi _ (by omega : j+1 ≤ n+1),if_pos (by omega),if_neg (by omega),List.append_nil,
        List.map_singleton,clean (by omega),ih (j+1) (by omega),sumN_single (isOT_psi_iff.mp h).2.1]
      exact sf_ot h
  have ha : Atomic M := by
    refine ⟨List.length_pos_iff.mp (by simp [M]),?_⟩
    intro j hj hl
    change j < (cap n i r).length at hl
    rw [cap_len] at hl
    unfold M
    by_cases h : j = n+2
    · rw [h,e0_of_col (last_col _ _ _)];omega
    rw [depth (by omega)];omega
  have he : ρ.o 0 = result (n-i) i r := by
    have h : cnt M ρ 0 1 = ρ.o 1 := by
      have hh : topped M 1 = false := by
        unfold M
        rw [topped,kids hi r (by omega : 1 ≤ n+1)]
        by_cases hj : 1 = i+1
        · simp [last_col,bump,show i = 0 by omega]
        have hn : 1 ≤ n := by omega
        simp [show i ≠ 0 by omega,hn,bump,spine hn i r]
      rw [cnt,if_neg (by exact (by decide : (1,1,1) ≠ (1,0,1))),if_neg (by simp [hh])]
    have hk : children M 0 = [1] := by simp [M,kids hi r (Nat.zero_le _)]
    have ht := result_ot (n-i) i hr
    rw [(hc _ (by simp [M] : 0 < M.length)).1,oRhs,(hc _ (by simp [M] : 0 < M.length)).2,vRhs,
      if_pos (show entry M 1 0 = 0 from rfl),hk,List.map_singleton,h,hu i 0 (by omega),
      sumN_single (isOT_psi_iff.mp ht).2.1]
    exact sf_ot ht
  exact ((Forest.atom hc ha hs.1 hs.2 (by rw [he];exact result_ot _ _ hr)).value hs.1 hs.2).trans he

#print axioms cap_eval
end Ytosk.Inverse.Index.OmegaTower

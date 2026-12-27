import Inverse.OmegaTrainRead

/-! # Shape of the second expansion at positive height -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

variable {C B : Mat}

theorem expand_block (h : C ≠ [] ∧ col C 0 = (k,r,0)) (B : Mat)
    (hp : par (B ++ C ++ [(d,r+1,0)]) 1 (B++C).length = some B.length) (n : Nat) :
    expand (B ++ C ++ [(d,r+1,0)]) n = B ++ copies C (d-k) n := by
  let N := B ++ C ++ [(d,r+1,0)]
  have hl := List.length_pos_iff.mpr h.1
  have he : N.length-1 = (B++C).length := by simp [N]
  have ht : TRIO.srow N (N.length-1) = 1 := by rw [he]; unfold N; rw [Sibling.row]; rfl
  have hc : col N (B++C).length = (d,r+1,0) := Blocks.col_right _ [(d,r+1,0)] 0
  have hb : col N B.length = (k,r,0) := by
    rw [← col_take _ (by simp; omega : B.length < (B++C).length),show N.take (B++C).length =
      B++C from List.take_left]
    exact (Blocks.col_right B C 0).trans h.2
  have hh : par N (TRIO.srow N (N.length-1)) (N.length-1) = some B.length := by
    rw [ht,he]; exact hp
  have hg (j : Nat) : TRIO.gcopy N B.length C.length (d-k) 0 j = liftBy (j*(d-k)) C := by
    rw [lift_shift,TRIO.shiftr01]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < C.length := by simpa using hi
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      ite_self,Nat.add_zero,← entry_eq]
    have hcol : col N (B.length+i) = C[i] := by
      rw [← col_take _ (by simp; omega : B.length+i < (B++C).length),
        show N.take (B++C).length = B++C from List.take_left, Blocks.col_right]
      simp [col,List.getD_eq_getElem?_getD,hi']
    exact congrArg (fun c => (c.1+j*(d-k),c.2)) hcol
  have hx : N.take B.length = B := by simp [N,List.append_assoc]
  change expand N n = _
  rw [expand_eq_gexp _ n (by simp [N]; omega) (fun h' => by
    have := h'.2.1; rw [he,← entry_eq,e1_of_col hc] at this; omega) hh,ht,he]
  simp only [← entry_eq,e0_of_col hb,e0_of_col hc]
  simp [TRIO.gexp,hx,TRIO.gcopies,hg,copies]

theorem end_cell (d r n : Nat) : cell d r (n+1) = cell d r n ++ [(d+(n+3),r+1,0)] := by
  rw [cell,rail_append,← List.append_assoc,show d+2+(n+1) = d+(n+3) by omega];rfl

theorem expand_cell (P : Mat) (d r n m : Nat) :
    expand (P ++ cell d r (n+1)) m = P ++ train d r n m := by
  have h := view (P := P) (M := P ++ cell d r (n+1)) (Q := []) (d := d) (r := r) (n := n+1)
    (by simp) (by simp)
  have hp := h.track.first h.first (le_refl (n+1))
  rw [end_cell,← List.append_assoc] at hp ⊢
  have he : P.length+2+(n+1) = (P++cell d r n).length := by simp;omega
  rw [he] at hp
  have hh := expand_block (k := d) (r := r) (C := cell d r n) ⟨by simp [cell],rfl⟩ P hp m
  rw [Nat.add_sub_cancel_left] at hh
  exact hh

theorem runs_end (d r n k : Nat) :
    runs d r n (k+1) = runs d r n k ++ cell (d+k) (r+k) n := by
  simp [runs,List.range_succ]

def trail (d r n k m : Nat) := runs d r (n+1) k ++ train (d+k) (r+k) n m

theorem expand_runs (d r n k m : Nat) :
    expand (runs d r (n+1) (k+1)) m = trail d r n k m := by
  rw [runs_end,expand_cell];rfl

theorem trail_zero (d r n m : Nat) : trail d r n 0 m = train d r n m := rfl

theorem trail_next (d r n k m : Nat) :
    trail d r n (k+1) m = cell d r (n+1) ++ trail (d+1) (r+1) n k m := by
  simp [trail,runs_next,Nat.add_left_comm,Nat.add_comm]

theorem trail_form (d r n k m : Nat) :
    1 < (trail d r n k (m+1)).length ∧
    col (trail d r n k (m+1)) 0 = (d,r,0) ∧
    col (trail d r n k (m+1)) 1 = (d+1,r+1,1) ∧
    ∀ i, 0 < i → i < (trail d r n k (m+1)).length → d < entry (trail d r n k (m+1)) 0 i := by
  induction k generalizing d r with
  | zero =>
    rw [trail_zero]
    refine ⟨by rw [train_next];simp;omega,?_,?_,fun i hi hl => by rw [train_depth hl];omega⟩
    · rw [train_next];rfl
    rw [train_next];rfl
  | succ k ih =>
    rw [trail_next]
    refine ⟨by simp;omega,rfl,rfl,?_⟩
    intro i hi hl
    by_cases hh : i < (cell d r (n+1)).length
    · rw [← entry_take _ _ hh,List.take_left,cell_depth hh];omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
    rw [Blocks.ent_right]
    rw [List.length_append] at hl
    obtain ⟨_,h,_,hh⟩ := ih (d+1) (r+1)
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [e0_of_col h];omega
    exact Nat.lt_trans (Nat.lt_succ_self _) (hh _ hi (Nat.lt_of_add_lt_add_left hl))

#print axioms expand_runs
theorem stage_order (n k j r : Nat) :
    isOT (app (peak (n+1) r) (node r (stage n k j))) = true :=
  isOT_app_of (peak_ot _ _) (stage_node _ _ _ _) (fun _ hq =>
    (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))

theorem stage_merge (n k j r : Nat) (hl : r < k) :
    sf (psi (natT r) (app (peak (n+1) r) (node r (stage n k j))) z) =
      psi (natT r) (stage n k j) z := by
  have hr : natT r < idx r := Strip.mono (Nat.lt_succ_self _)
  have he : spArg (natT r) z (peak (n+1) r) = peak (n+1) r := by
    have h := sf_psi_spArg (isOT_natT r) (peak_ot (n+1) r)
    exact (psi.inj (h.symm.trans (sf_ot ((valid (n+1) r).valid (isOT_natT _))))).2.1
  rw [sf_psi_spArg (isOT_natT _) (stage_order _ _ _ _),spArg_app,he]
  change psi _ (Normal.feed _ _ _ _) _ = _
  rw [Mountain.reset hr (above_prev _ _ _ hl)]
  have ho : isOT (node r (stage n k j)) = true := stage_node _ _ _ _
  rw [Ramp.high_feed (Ramp.mass_high (stage_mass _ _ _) _) hr ho]

theorem trail_read (he : M = P ++ trail d r n k (j+2)) (hc : Cons M ρ)
    (ctx : Context M ρ P.length r) :
    ρ.o P.length = psi (natT r) (stage n (r+k) j) z := by
  induction k generalizing d r P with
  | zero =>
    rw [trail_zero] at he
    exact ((train_view he).value hc ctx (by rw [he,List.length_append])).trans (gamma_next n r j)
  | succ k ih =>
    let A := P ++ cell d r (n+1)
    let R := trail (d+1) (r+1) n k (j+2)
    rw [trail_next,← List.append_assoc] at he
    change M = A ++ R at he
    obtain ⟨hl,h0,h1,h2⟩ := trail_form (d+1) (r+1) n k (j+1)
    have ht : A.length+1 < M.length := by rw [he,show (A++R).length = A.length+R.length from List.length_append];exact Nat.add_lt_add_left hl _
    have hh : col M A.length = (d+1,r+1,0) := by rw [he];exact (Blocks.col_right A R 0).trans h0
    have v : View M P.length d r (n+1) A.length := view he (fun _ => e0_of_col h0)
    have hm := v.track.len
    have hv : ρ.v P.length = natT r := ctx.sub hc (by omega) v.root v.tag
    have hk := v.kids (by
      intro i hi hl
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
      rw [he,show (A++R).length = A.length+R.length from List.length_append] at hl
      rw [he,Blocks.ent_right]
      exact h2 i (by omega) (Nat.lt_of_add_lt_add_left hl))
    rw [if_pos (by omega)] at hk
    have hp : par M 0 A.length = some P.length := (mem_children_iff.mp (by rw [hk];simp)).2
    have hs : Context M ρ A.length (r+1) := by
      right
      rw [ancL_eq hp]
      refine ⟨P.length,by simp,by rw [e1_of_col v.root],hv,?_⟩
      intro i hi hi'
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      have := mem_ancL_lt hi;omega
    have hu : cnt M ρ P.length (P.length+1) = peak (n+1) r :=
      v.count hc hv (fun _ => e2_of_col hh) (peak_ot _ _)
    have hx : ρ.o A.length = node r (stage n (r+1+k) j) := ih he hs
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
      hu,Lift.clean (e2_of_col hh),hx,← List.singleton_append,sumN_snoc,sumN_single (peak_ot _ _),
      add_eq_app (stage_order _ _ _ _),sf_ot (stage_order _ _ _ _),show r+k.succ = r+1+k by omega]
    exact stage_merge _ _ _ _ (by omega)

theorem standard_runs (n k : Nat) : Principal.standard (runs 0 0 n k) := by
  rw [← expand_top]
  exact ⟨.exp _ (top_data _).1.1,expand_ne_SRO (top_data _).1.1 _⟩

theorem second_value (n k j : Nat) :
    evaluate (expand (runs 0 0 (n+1) (k+1)) (j+2)) = psi z (stage n k j) z := by
  have hs : Principal.standard (expand (runs 0 0 (n+1) (k+1)) (j+2)) :=
    ⟨.exp _ (standard_runs _ _).1,expand_ne_SRO (standard_runs _ _).1 _⟩
  rw [expand_runs] at hs ⊢
  let M := trail 0 0 n k (j+2)
  obtain ⟨hl,_,_,hh⟩ := trail_form 0 0 n k (j+1)
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt hl),hh⟩
  have hc := consistent hs.1 hs.2
  have he : (valuation M).o 0 = psi z (stage n k j) z := by
    simpa using trail_read (P := []) (show M = [] ++ trail 0 0 n k (j+2) from rfl) hc (.inl rfl)
  exact ((Forest.atom hc ha hs.1 hs.2 (by rw [he];exact stage_ot _ _ _)).value hs.1 hs.2).trans he

theorem second_bounds (n k : Nat) : Remaining.At (runs 0 0 (n+1) (k+1)) := by
  have he : evaluate (runs 0 0 (n+1) (k+1)) = psi z (peak (n+1) k) z := by
    rw [← expand_top];exact (data _ _).value (.exp _ (top_data _).1.1)
      (expand_ne_SRO (top_data _).1.1 _)
  rw [Remaining.At,he]
  refine ⟨(valid _ _).ot,fun j => ⟨j+2,le_rfl,?_⟩⟩
  rw [second_value];exact stage_bounds _ _ _

#print axioms second_bounds
end Ytosk.Inverse.Index.OmegaTower

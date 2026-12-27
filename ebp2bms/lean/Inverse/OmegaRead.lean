import Inverse.OmegaView

/-! # Reading all positive expansions of an omega-indexed tower -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Mountain (Mass reset)
open Normal (feed omega_psi omega_ot)

def peak (n r : Nat) := tower wT (Om (idx r)) (n+1)

theorem valid (n r : Nat) : Gap wT (tower wT (Om (idx r)) n) := by
  have h := Deep.idx_lt r
  have g := gap (s := wT) (x := idx r) (by decide) (by decide) (isOT_natT _)
    (Strip.mono (Nat.succ_pos r)) h
  exact g.iterate (psi_lt_psi.mpr (.inl h)) _

theorem peak_ot (n r : Nat) : isOT (peak n r) = true := (isOT_psi_iff.mp (valid n r).ot).2.1

theorem mass (n r : Nat) : Mass (peak n r) := by
  have hg : Lift.W ≤ peak n r := Mountain.upper_ge _
  refine ⟨peak_ot _ _,hg,?_⟩
  intro q hq
  have he : q = peak n r := List.mem_singleton.mp hq
  exact he.symm ▸ hg

theorem mono (n : Nat) : StrictMono (peak n) := fun _ _ h =>
  tower_rise (psi_lt_psi.mpr (.inl (Strip.mono (Nat.succ_lt_succ h)))) _

theorem node_ot (n r k : Nat) : isOT (node r (peak n k)) = true :=
  (valid n k).valid (isOT_natT _)

theorem ordered (n r k : Nat) : isOT (app (peak n r) (node r (peak n k))) = true :=
  isOT_app_of (peak_ot _ _) (node_ot _ _ _) (fun _ hq =>
    (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))

theorem merge (n : Nat) (hl : r < k) :
    sf (psi (natT r) (app (peak n r) (node r (peak n k))) z) = psi (natT r) (peak n k) z := by
  have hr : natT r < idx r := Strip.mono (Nat.lt_succ_self _)
  have he : spArg (natT r) z (peak n r) = peak n r := by
    have h := sf_psi_spArg (isOT_natT r) (peak_ot n r)
    exact (psi.inj (h.symm.trans (sf_ot ((valid n r).valid (isOT_natT _))))).2.1
  rw [sf_psi_spArg (isOT_natT _) (ordered _ _ _),spArg_app,he]
  change psi _ (feed _ _ _ _) _ = _
  rw [reset hr (mono n hl),Ramp.high_feed (Ramp.mass_high (mass _ _) _) hr (node_ot _ _ _)]

theorem high (hi : 0 < i) (hl : i < (runs d r n (k+1)).length) :
    d < entry (runs d r n (k+1)) 0 i := by
  induction k generalizing d r i with
  | zero =>
    rw [runs_next,show runs _ _ _ 0 = [] from rfl,List.append_nil] at hl ⊢
    have h := view (M := cell d r n) (d := d) (r := r) (n := n) (P := []) (Q := []) (by simp) (by simp)
    exact h.high_all hi hl
  | succ k ih =>
    rw [runs_next] at hl ⊢
    by_cases he : i < (cell d r n).length
    · rw [← entry_take _ _ he,List.take_left]
      have h := view (M := cell d r n) (d := d) (r := r) (n := n) (P := []) (Q := []) (by simp) (by simp)
      exact h.high_all hi he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    rw [Blocks.ent_right]
    cases i with
    | zero => rw [runs_next];exact Nat.lt_succ_self _
    | succ i =>
      rw [List.length_append] at hl
      exact (Nat.lt_succ_self _).trans (ih (Nat.succ_pos _) (Nat.lt_of_add_lt_add_left hl))

theorem read (he : M = P ++ runs d r n (k+1)) (hc : Cons M ρ)
    (hv : ρ.v P.length = natT r) :
    ρ.o P.length = psi (natT r) (peak n (r+k)) z := by
  induction k generalizing d r P with
  | zero =>
    rw [runs_next,show runs (d+1) (r+1) n 0 = [] from rfl,List.append_nil] at he
    have v := view (M := M) (P := P) (Q := []) (d := d) (r := r) (n := n)
      (by simpa using he) (by simp)
    have ht := v.track.len
    have hh : (P ++ cell d r n).length = M.length := congrArg List.length he.symm
    have hk := v.kids (by intros;omega)
    rw [if_neg (by omega)] at hk
    have hu : cnt M ρ P.length (P.length+1) = peak n r := v.count hc hv (by intros;omega) (peak_ot n r)
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_singleton,hu,
      sumN_single (peak_ot _ _)]
    exact sf_ot ((valid n r).valid (isOT_natT _))
  | succ k ih =>
    let A := P ++ cell d r n
    let R := runs (d+1) (r+1) n (k+1)
    rw [runs_next,← List.append_assoc] at he
    change M = A ++ R at he
    have h0 : col R 0 = (d+1,r+1,0) := by unfold R;rw [runs_next];rfl
    have h1 : col R 1 = (d+2,r+2,1) := by unfold R;rw [runs_next];rfl
    have ht : A.length+1 < M.length := by rw [he,show (A ++ R).length = A.length + R.length from List.length_append];simp [R,runs_next,cell]
    have hh : col M A.length = (d+1,r+1,0) := by rw [he];exact (Blocks.col_right A R 0).trans h0
    have hs : entry M 0 (A.length+1) = d+2 := by rw [he,Blocks.ent_right];exact e0_of_col h1
    have v : View M P.length d r n A.length := view he (fun _ => e0_of_col h0)
    have hm := v.track.len
    have hk := v.kids (by
      intro i hi hl
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
      rw [he,show (A ++ R).length = A.length + R.length from List.length_append] at hl
      rw [he,Blocks.ent_right]
      exact high (by omega) (Nat.lt_of_add_lt_add_left hl))
    rw [if_pos (by omega)] at hk
    have hu : cnt M ρ P.length (P.length+1) = peak n r :=
      v.count hc hv (fun _ => e2_of_col hh) (peak_ot n r)
    have hx : ρ.o A.length = node r (peak n (r+1+k)) := ih he (v.after hc hv ht hh hs)
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
      hu,Lift.clean (e2_of_col hh),hx,← List.singleton_append,sumN_snoc,sumN_single (peak_ot _ _),
      add_eq_app (ordered _ _ _),sf_ot (ordered _ _ _),show r+k.succ = r+1+k by omega]
    exact merge n (by omega)

#print axioms read

theorem limit_seq (n k : Nat) : cof (term wT (n+1)) = .omega ∧
    fs (term wT (n+1)) (natT k) = psi z (tower wT (Om (natT k)) (n+1)) z := by
  have h (i : Nat) : cof (tower wT z (i+1)) = .omega ∧
      fs (tower wT z (i+1)) (natT k) = tower wT (Om (natT k)) i := by
    induction i with
    | zero => exact ⟨rfl,Mountain.fs_W k⟩
    | succ i ih =>
      obtain ⟨hh,he⟩ := omega_psi wT ih.1 k
      rw [ih.2] at he
      exact ⟨hh,he⟩
  obtain ⟨hh,he⟩ := h (n+1)
  obtain ⟨hh',he'⟩ := omega_psi z hh k
  rw [he] at he'
  exact ⟨hh',he'⟩

theorem data (n k : Nat) : Stack.Roots (expand (top n) (k+1)) (psi z (peak n k) z) := by
  have hs : Std (expand (top n) (k+1)) := .exp _ (top_data n).1.1
  rw [expand_top] at hs ⊢
  have ha : Atomic (runs 0 0 n (k+1)) := ⟨by simp [runs_next,cell],fun _ => high⟩
  apply Stack.Roots.atom ⟨(valid n k).ot,_,_,rfl⟩
  intro P ρ rk hc _
  rw [ha.roots_eq hs,List.map_singleton,Nat.add_zero]
  have hv : ρ.v P.length = natT 0 := by
    have hl : P.length < (P ++ runs 0 0 n (k+1)).length := by simp [runs_next,cell]
    rw [(hc _ hl).2,vRhs,if_pos (by rw [runs_next];exact Blocks.ent_right P _ 1 0)];rfl
  exact congrArg (fun x => [x]) (by simpa using read (P := P) (d := 0) (n := n) (k := k) rfl hc hv)

theorem value (n : Nat) : evaluate (top n) = term wT (n+1) :=
  (top_data n).2.value (top_data n).1.1 (top_data n).1.2

theorem eval_step (n k : Nat) :
    evaluate (expand (top n) (k+1)) = fs (evaluate (top n)) (natT (k+1)) := by
  rw [value,(limit_seq _ _).2]
  exact (data n k).value (.exp _ (top_data n).1.1) (expand_ne_SRO (top_data n).1.1 _)

theorem bounds (n : Nat) : Remaining.At (top n) := by
  have ho := (top_data n).2
  have ht : isOT (term wT (n+1)) = true := by
    rw [← value];exact ho.value (top_data n).1.1 (top_data n).1.2 ▸ ho.ot
  have hc := (limit_seq n 0).1
  refine ⟨by rw [value];exact ht,fun k => ⟨k+2,le_rfl,?_⟩⟩
  rw [eval_step,value]
  exact ⟨(Nested.increasing hc (by omega : k < k+2)).le,(omega_ot ht hc _).2⟩

#print axioms eval_step
#print axioms bounds
end Ytosk.Inverse.Index.OmegaTower

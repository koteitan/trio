import Inverse.OmegaTip

/-! # Valuation of a prefix ending inside the last group of copies -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

variable {R : Mat}

def Body (d r : Nat) (R : Mat) (x : T) :=
  1 < R.length ∧ col R 0 = (d,r,0) ∧ (∀ i, 0 < i → i < R.length → d < entry R 0 i) ∧
    ∀ {P M : Mat} {ρ : Valn}, M = P ++ R → Cons M ρ → Context M ρ P.length r →
      ρ.o P.length = psi (natT r) x z

theorem cap_body (d r n j : Nat) : Body d r (capped d r n j) (exactArg n r j) := by
  have hl : 1 < (train d r n (j+1)).length := by rw [train_len,Nat.mul_succ];omega
  refine ⟨by rw [capped,List.length_append];omega,?_,?_,?_⟩
  · rw [capped,train_next];rfl
  · intro i hi hi'
    rw [tip_eq,List.length_take] at hi'
    rw [tip_eq,entry_take _ _ (lt_min_iff.mp hi').1,train_depth (lt_min_iff.mp hi').2];omega
  intro P M ρ he hc ctx
  have ht : col M (P.length + (n+3)*(j+1)) = (d+(n+3)*(j+1),r,0) := by
    rw [he,capped,← List.append_assoc,← train_len d r n (j+1),← List.length_append]
    exact Blocks.col_right _ _ 0
  apply Eq.trans _ (next_original n r j)
  exact tip_read (train_tip he) hc ctx (by rw [he,capped];simp;omega) ht

theorem Body.cons (h : Body (d+1) (r+1) R x) (ho : isOT (psi z x z) = true)
    (hm : Mountain.Mass x) (hl : peak n r < x) : Body d r (cell d r n ++ R) x := by
  have hnode : isOT (node r x) = true :=
    isOT_psi_iff.mpr ⟨isOT_natT _,hm.ot,rfl,z_le _,fun _ hh =>
      comps_lt ho _ (comps_mono (z_le _) hh)⟩
  have ho' : isOT (app (peak n r) (node r x)) = true :=
    isOT_app_of (peak_ot _ _) hnode (fun _ hq =>
      (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))
  obtain ⟨hl',h0,h2,hread⟩ := h
  refine ⟨by simp;omega,rfl,?_,?_⟩
  · intro i hi hi'
    by_cases h : i < (cell d r n).length
    · rw [← entry_take _ _ h,List.take_left,cell_depth h];omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [List.length_append] at hi'
    rw [Blocks.ent_right]
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [e0_of_col h0];omega
    exact (Nat.lt_succ_self _).trans (h2 _ hi (Nat.lt_of_add_lt_add_left hi'))
  intro P M ρ he hc ctx
  let A := P ++ cell d r n
  rw [← List.append_assoc] at he
  change M = A ++ R at he

  have ht : A.length+1 < M.length := by rw [he,show (A++R).length = A.length+R.length from List.length_append];exact Nat.add_lt_add_left hl' _
  have hh : col M A.length = (d+1,r+1,0) := by rw [he];exact (Blocks.col_right A R 0).trans h0
  have v : View M P.length d r n A.length := view he (fun _ => e0_of_col h0)
  have hm₀ := v.track.len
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
  have hu : cnt M ρ P.length (P.length+1) = peak n r :=
    v.count hc hv (fun _ => e2_of_col hh) (peak_ot _ _)
  have hx : ρ.o A.length = node r x := hread he hc hs
  rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
    hu,Lift.clean (e2_of_col hh),hx,← List.singleton_append,sumN_snoc,sumN_single (peak_ot _ _),
    add_eq_app ho',sf_ot ho']
  have hr : natT r < idx r := Strip.mono (Nat.lt_succ_self _)
  have he' : spArg (natT r) z (peak n r) = peak n r := by
    have h := sf_psi_spArg (isOT_natT r) (peak_ot n r)
    exact (psi.inj (h.symm.trans (sf_ot ((valid n r).valid (isOT_natT _))))).2.1
  rw [sf_psi_spArg (isOT_natT _) ho',spArg_app,he']
  change psi _ (Normal.feed _ _ _ _) _ = _
  rw [Mountain.reset hr hl,Ramp.high_feed (Ramp.mass_high hm _) hr hnode]

theorem Body.wrap (h : Body (d+k) (r+k) R x) (ho : isOT (psi z x z) = true)
    (hm : Mountain.Mass x) (hl : ∀ i < r+k, peak n i < x) :
    Body d r (runs d r n k ++ R) x := by
  induction k generalizing d r with
  | zero => exact h
  | succ k ih =>
    rw [runs_next,List.append_assoc]
    apply Body.cons _ ho hm (hl r (by omega))
    exact ih (by rw [show d+1+k = d+k.succ by omega,show r+1+k = r+k.succ by omega];exact h)
      (by rw [show r+1+k = r+k.succ by omega];exact hl)

theorem Body.eval (h : Body 0 0 M x) (hs : Principal.standard M)
    (ho : isOT (psi z x z) = true) : evaluate M = psi z x z := by
  obtain ⟨hl,_,hh,hr⟩ := h
  have ha : Atomic M := ⟨List.length_pos_iff.mp (by omega),hh⟩
  have hc := consistent hs.1 hs.2
  have he : (valuation M).o 0 = psi z x z := hr (P := []) rfl hc (.inl rfl)
  exact ((Forest.atom hc ha hs.1 hs.2 (by rw [he];exact ho)).value hs.1 hs.2).trans he

def window (n k j : Nat) :=
  runs 0 0 (n+1) k ++ capped k k n (j+1)

theorem window_body (n k j : Nat) : Body 0 0 (window n k j) (exactArg n k (j+1)) := by
  have hm : Mountain.Mass (exactArg n k (j+1)) := by
    have hg : Lift.W ≤ exactArg n k (j+1) := Mountain.upper_ge _
    exact ⟨isOT_arg (exact_ot _ _ _),hg,fun _ h => by rw [List.mem_singleton.mp h];exact hg⟩
  apply Body.wrap (k := k) (by simpa using cap_body k k n (j+1)) (exact_ot _ _ _) hm
  intro i hi
  rw [Nat.zero_add] at hi
  exact (above_prev n k j hi).trans (tower_rise (bracket n k j).2 _)

#print axioms window_body

theorem take_window (n k j : Nat) :
    (expand (runs 0 0 (n+1) (k+1)) (j+3)).take ((window n k j).length) = window n k j := by
  rw [expand_runs,trail,window,Nat.zero_add,List.length_append,List.take_append,
    List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hl : (capped k k n (j+1)).length = (n+3)*(j+1+1)+1 := by simp [capped]
  rw [hl,tip_eq]

theorem window_std (n k j : Nat) : Principal.standard (window n k j) := by
  rw [← take_window]
  exact Sibling.take ⟨.exp _ (standard_runs _ _).1,expand_ne_SRO (standard_runs _ _).1 _⟩

def stepState (n k : Nat) : trio.State := ⟨runs 0 0 (n+1) (k+1),standard_runs _ _⟩

theorem child_eq (n k : Nat) : child (n+1) (k+1) = stepState n k := Subtype.ext (expand_top _ _)

theorem sub_hit (n k : Nat) : Locate.Hit (sub n k) (stepState n k) :=
  child_eq n k ▸ child_hit (n+1) (k+1)

def second (n k : Nat) : Nat → trio.State
  | 0 => child (n+1) k
  | j+1 => ⟨window n k j,window_std n k j⟩

open Term (exbOT)
open Relation
open BMRank (rank)

theorem first_term (n k : Nat) :
    exbOT.step (sub n k) 0 = exbOT.step (source (n+1)) k := by
  apply Subtype.ext
  apply read_inj
  rw [actual,step_eq,value,(limit_seq _ _).2];rfl

theorem second_val (n k j : Nat) :
    Val (second n k j).1 (readTerm (exbOT.step (sub n k) j).1) := by
  cases j with
  | zero =>
    rw [first_term]
    exact (child_hit _ _).sound
  | succ j =>
    rw [actual,← (window_body _ _ _).eval (window_std _ _ _) (exact_ot _ _ _)]
    exact evaluate_val (window_std _ _ _).1 (window_std _ _ _).2

theorem middle (n k j : Nat) :
    rank (trio.step (stepState n k) (j+2)) < rank (second n k (j+1)) ∧
    rank (second n k (j+1)) < rank (trio.step (stepState n k) (j+3)) := by
  have h1 : window n k j = expand (runs 0 0 (n+1) (k+1)) (j+2) ++
      [(k+(n+3)*(j+2),k,0)] := by
    rw [expand_runs,trail,window,capped,Nat.zero_add,List.append_assoc]
  constructor
  · apply Peel.lex.mpr
    change TRIO.seqlex _ (window n k j)
    rw [h1];exact TRIO.seqlex_prefix (by simp) _
  apply Peel.lex.mpr
  let M := expand (runs 0 0 (n+1) (k+1)) (j+3)
  have hl : (window n k j).length < M.length := by
    unfold M
    rw [h1,expand_runs,expand_runs]
    simp [trail,Nat.mul_succ]
  have he : M = window n k j ++ M.drop (window n k j).length := by
    exact ((List.take_append_drop _ M).symm.trans (by rw [show M.take _ = _ from take_window n k j]))
  change TRIO.seqlex (window n k j) M
  exact he.symm ▸ TRIO.seqlex_prefix (by simp;omega : M.drop (window n k j).length ≠ []) _

#print axioms second_val
#print axioms middle
theorem raw_middle (n k j : Nat) :
    TransGen (bmsAllL 2).Rel ((bmsAllL 2).step (embed (stepState n k)) (j+1)) (embed (second n k (j+1))) ∧
    TransGen (bmsAllL 2).Rel (embed (second n k (j+1))) ((bmsAllL 2).step (embed (stepState n k)) (j+2)) := by
  have he (i : Nat) : (bmsAllL 2).step (embed (stepState n k)) i =
      embed (trio.step (stepState n k) (i+1)) := (expand_bridge (stepState n k).2.1 _).symm
  rw [he,he,Extension.raw_reach,Extension.raw_reach]
  exact middle _ _ _

theorem second_step (n k j : Nat) :
    TransGen (bmsAllL 2).Rel (embed (second n k j)) (embed (stepState n k)) := by
  cases j with
  | zero =>
    have h := child_hit (n+1) k
    rw [← first_term n k] at h
    have hn : (sub n k).1 ≠ .nil := by
      intro he
      have hh := sub_eq n k
      rw [he] at hh;contradiction
    exact h.step (sub_hit _ _) ⟨hn,0,rfl⟩
  | succ j =>
    rw [Extension.raw_reach]
    apply (middle n k j).2.trans
    apply BMRank.decrease
    refine ⟨?_,_,rfl⟩
    change runs 0 0 (n+1) (k+1) ≠ []
    simp [runs_next,cell]

theorem second_cofinal (n k : Nat) (C : (bmsAllL 2).State)
    (hr : (bmsAllL 2).Rel C (embed (stepState n k))) :
    ∃ j, TransGen (bmsAllL 2).Rel C (embed (second n k j)) := by
  obtain ⟨_,j,rfl⟩ := hr
  refine ⟨j+1,?_⟩
  have he : (bmsAllL 2).step (embed (stepState n k)) j =
      embed (trio.step (stepState n k) (j+1)) := (expand_bridge (stepState n k).2.1 _).symm
  rw [he,Extension.raw_reach]
  exact lt_of_le_of_lt (BMRank.le (expansion_reach _ (by omega : j+1 ≤ j+2))) (middle n k j).1

#print axioms raw_middle
#print axioms second_step
#print axioms second_cofinal
end Ytosk.Inverse.Index.OmegaTower

import Inverse.OmegaCarry

/-! # The last prefix has the largest value for every positive expansion -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)


theorem trail_part (he : M = P ++ (trail d r n k (j+1)).take l)
    (hl : 0 < l) (hu : l ≤ (trail d r n k (j+1)).length)
    (hc : Cons M ρ) (ctx : Context M ρ P.length r) :
    ∃ y, Partial (n+1) r k y ∧ ρ.o P.length = psi (natT r) y z ∧
      (l < (trail d r n k (j+1)).length → y < finish n r j k) ∧
      (l = (trail d r n k (j+1)).length → y = finish n r j k) := by
  induction k generalizing d r P l with
  | zero =>
    rw [trail_zero] at he hu ⊢
    rcases hu.eq_or_lt with h|h
    · rw [h,List.take_length] at he
      refine ⟨_,finish_partial n r j 0,?_,by omega,fun _ => rfl⟩
      rw [(train_view he).value hc ctx (by rw [he,List.length_append]),finish,climb_gamma];rfl
    obtain ⟨y,hy,hy',hs,_⟩ := portion he hl hu hc ctx
    exact ⟨y,hy,hy',hs,by omega⟩
  | succ k ih =>
    let L := cell d r (n+1)
    let R := trail (d+1) (r+1) n k (j+1)
    have hr : 1 < R.length := (trail_form _ _ _ _ _).1
    rw [trail_next] at he hu ⊢
    change l ≤ (L++R).length at hu
    rw [List.length_append] at hu ⊢
    by_cases h : l ≤ L.length
    · rw [List.take_append_of_le_length h] at he
      obtain ⟨x,hx,ho,_⟩ := one_part he hl h hc ctx
      refine ⟨_,⟨hx.ot,hx.high,hx.le.trans_lt (mono _ (by omega : r < r+(k+1)))⟩,
        ho,fun _ => hx.le.trans_lt (carry_gt _ _ _),?_⟩
      change l = L.length + R.length → _
      omega
    let A := P ++ L
    let m := l-L.length
    let Q := R.take m
    have hx : 0 < m := Nat.sub_pos_of_lt (by omega)
    have hm : m ≤ R.length := by unfold m;omega
    have hh : M = A ++ Q := by
      change M = P ++ (L ++ R).take l at he
      rw [List.take_append,List.take_of_length_le (by omega),← List.append_assoc] at he
      exact he
    have ht : M.length = A.length+m := by rw [hh,List.length_append,List.length_take,min_eq_left hm]
    have h0 : col Q 0 = (d+1,r+1,0) := by
      rw [show Q = R.take m from rfl,col_take _ hx]
      exact (trail_form _ _ _ _ _).2.1
    have h1 : col M A.length = (d+1,r+1,0) := by
      rw [hh];exact (Blocks.col_right _ _ 0).trans h0
    have v : View M P.length d r (n+1) A.length := view hh (fun _ => e0_of_col h0)
    have hv : ρ.v P.length = natT r := ctx.sub hc (by have := v.track.len;omega) v.root v.tag
    have hk := v.kids (by
      intro i hi hi'
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi.le
      rw [hh,Blocks.ent_right,show Q = R.take m from rfl,entry_take _ _ (by omega : t < m)]
      exact (trail_form _ _ _ _ _).2.2.2 _ (by omega) (by change t < R.length;omega))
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
    obtain ⟨x,hx',hx'',hlt,heq⟩ := ih hh hx hm hs
    have hcnt : cnt M ρ P.length (P.length+1) = peak (n+1) r :=
      v.count hc hv (fun _ => e2_of_col h1) (peak_ot _ _)
    refine ⟨_,hx'.up,?_,?_,?_⟩
    · rw [(hc _ (by have := v.track.len;omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
        hcnt,Lift.clean (e2_of_col h1),hx'',← List.singleton_append,sumN_snoc,sumN_single (peak_ot _ _)]
      change sf (psi _ (sf (add _ (node r x))) _) = _
      rw [add_eq_app hx'.order,sf_ot hx'.order]
      exact hx'.carry_eq
    · change l < L.length + R.length → _
      intro hlt'
      exact carry_lt (hlt (by change m < R.length;unfold m;omega))
    change l = L.length + R.length → _
    intro he'
    rw [heq (by change m = R.length;unfold m;omega),finish]

#print axioms trail_part


theorem trail_eval (hl : i ≤ (expand (stepState n k).1 (j+1)).length) :
    let E := expand (stepState n k).1 (j+1)
    (i < E.length → evaluate (E.take i) < psi z (finish n 0 j k) z) ∧
    (i = E.length → evaluate (E.take i) = psi z (finish n 0 j k) z) := by
  let R := trail 0 0 n k (j+1)
  have hs := Sibling.take (i := i) (M := expand (stepState n k).1 (j+1))
    ⟨.exp _ (stepState n k).2.1,expand_ne_SRO (stepState n k).2.1 _⟩
  rw [show expand (stepState n k).1 (j+1) = R from expand_runs _ _ _ _ _] at hl hs ⊢
  obtain ⟨ht,_,_,hh⟩ := trail_form 0 0 n k j
  by_cases hi : i = 0
  · subst i
    exact ⟨fun _ => z_lt_psi _ _ _,fun h => by change 0 = (trail _ _ _ _ _).length at h;omega⟩
  let N := R.take i
  have hm : N.length = i := List.length_take.trans (min_eq_left hl)
  have ha : Atomic N := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro t ht' ht''
    rw [show N = R.take i from rfl,entry_take _ _ (by omega : t < i)]
    exact hh _ ht' (by change t < R.length;omega)
  have hc : Cons N (valuation N) := consistent hs.1 hs.2
  obtain ⟨y,hy,he,hu,hv⟩ := trail_part (P := []) (show N = [] ++ R.take i from rfl)
    (by omega) hl hc (.inl rfl)
  change (valuation N).o 0 = psi z y z at he
  have hr := Forest.atom hc ha hs.1 hs.2 (by rw [he];exact hy.ot)
  dsimp only
  rw [hr.value hs.1 hs.2,he]
  exact ⟨fun h => psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hu h⟩),fun h => by rw [hv h]⟩

theorem trail_value (n k j : Nat) :
    evaluate (expand (stepState n k).1 (j+1)) = psi z (finish n 0 j k) z := by
  simpa using (trail_eval (n := n) (k := k) (j := j) le_rfl).2 rfl

theorem trail_bound (hl : i < (expand (stepState n k).1 (j+1)).length) :
    evaluate ((expand (stepState n k).1 (j+1)).take i) < evaluate (expand (stepState n k).1 (j+1)) := by
  rw [trail_value];exact (trail_eval hl.le).1 hl

#print axioms trail_bound
end Ytosk.Inverse.Index.OmegaTower


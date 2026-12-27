import Inverse.IndexLocal

/-! # Reaching a second copy of the last unit from a horizontal row -/
namespace Ytosk.Inverse.Index
open Forest Sibling
open Principal (standard)
variable {P M N : Mat} {d j i n : Nat}

theorem shorten (hi : i < n) (hs : Principal.standard (P ++ rail d j n ++ [(d+i+1,0,0)])) :
    Principal.standard (P ++ rail d j n ++ [(d+i,j,0)]) := by
  let M := P ++ rail d j n
  let N := M ++ [(d+i+1,0,0)]
  have hl : M.length = P.length+n := by simp [M]
  have hc : col N M.length = (d+i+1,0,0) := Blocks.col_right _ [(d+i+1,0,0)] 0
  have hh (k : Nat) (hk : k < n) : col N (P.length+k) = (d+k,j,0) := by
    rw [← col_take _ (by omega : P.length+k < M.length),show N.take M.length = M from List.take_left,
        show M = P ++ rail d j n from rfl]
    rw [Blocks.col_right];exact rail_col hk
  have hp : par N 0 M.length = some (P.length+i) := by
    rw [par0_spec,e0_of_col hc,e0_of_col (hh _ hi)]
    refine ⟨by omega,by omega,?_⟩
    intro k hk hk'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : P.length ≤ k)
    rw [e0_of_col (hh k (by omega))];omega
  have he : Copy N M (P.length+i) 0 0 := copy (Sibling.row _ _) hp (by simp) rfl rfl
  exact (he.first hs (hh i hi)).2

theorem after_rail (hd : 0 < d) (hs : Principal.standard (P ++ rail d j (n+1))) :
    Principal.standard (P ++ rail d j n ++ [(d,0,0)]) := by
  rw [rail_append,← List.append_assoc] at hs
  suffices ∀ i ≤ n, Principal.standard (P ++ rail d j n ++ [(d+i,j,0)]) from
    Levels.lower_index_all hd (this 0 (Nat.zero_le _)) (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact hs
  | of_succ i hi ih => exact shorten hi (Levels.lower_index_all (by omega) ih (Nat.zero_le _))

/-- A final plain column one level above the marker repeats the whole suffix. -/
theorem twice {A : Mat} {k r : Nat} (hc : col M 0 = (d,k,r))
    (hl : 0 < M.length) (hm : ∀ t, 0 < t → t < M.length → d < entry M 0 t) :
    expand (A ++ M ++ [(d+1,0,0)]) 2 = A ++ M ++ M := by
  let P := A ++ M
  let N := P ++ [(d+1,0,0)]
  have hh : P.length = A.length+M.length := List.length_append
  have hv : col N P.length = (d+1,0,0) := Blocks.col_right _ [(d+1,0,0)] 0
  have hp : par N 0 P.length = some A.length := by
    rw [par0_spec,e0_of_col hv]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : A.length < P.length),show N.take P.length = P from List.take_left]
      exact Nat.lt_succ_of_le (le_of_eq ((Blocks.ent_right A M 0 0).trans (e0_of_col hc)))
    intro t ht ht'
    rw [← entry_take _ _ ht',show N.take P.length = P from List.take_left]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    exact (hm t (by omega) (by omega)).trans_eq (Blocks.ent_right A M 0 t).symm
  have he : Copy N P A.length 0 0 := copy (Sibling.row _ _) hp (by simp) rfl rfl
  have hpre : N.take A.length = A := by simp [N,P,List.append_assoc]
  have hg (i : Nat) : TRIO.gcopy N A.length M.length 0 0 i = M := Woods.same_copy _ _ _ _
  change expand N 2 = _
  rw [he.step,TRIO.gexp,hpre,show P.length-A.length = M.length by omega,TRIO.gcopies,
    show List.range 2 = [0,1] from rfl]
  simp [hg]

theorem replay {A : Mat} {k r : Nat} (hc : col M 0 = (d,k,r))
    (hl : 0 < M.length) (hm : ∀ t, 0 < t → t < M.length → d < entry M 0 t)
    (hs : Principal.standard (A ++ M ++ rail (d+1) j (n+1))) :
    Principal.standard (A ++ M ++ rail (d+1) j n ++ M) := by
  have hs' := after_rail (by omega) hs
  let U := rail (d+1) j n
  have hh := twice (A := A) (M := M ++ U)
    (by rw [← col_take _ hl,List.take_left,hc] : col (M ++ U) 0 = (d,k,r))
    (by simp;omega) (by
      intro t ht ht'
      by_cases hi : t < M.length
      · rw [← entry_take _ _ hi,List.take_left];exact hm _ ht hi
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [Blocks.ent_right]
      exact greater (by rw [List.length_append] at ht';exact Nat.lt_of_add_lt_add_left ht'))
  rw [← List.append_assoc,← List.append_assoc] at hh
  have h : Principal.standard (A ++ M ++ U ++ M ++ U) := hh ▸ (show Principal.standard (expand _ 2) from
    ⟨.exp _ hs'.1,expand_ne_SRO hs'.1 _⟩)
  simpa only [List.take_left] using (Sibling.take (i := (A ++ M ++ U ++ M).length) h)

#print axioms replay
end Ytosk.Inverse.Index

namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Locate
variable (Y : exbE0.State)

open TrioSucc (lastExp)

theorem last_unit (α : Term) (hn : α ≠ .nil) :
    ∀ d r p i, (auState d r p i α).2.2.1 = false →
       2 ≤ (auState d r p i α).1 ∧
       ∃ Q, addUnits d r p i α = Q ++
         bodyU (lastExp α) ((auState d r p i α).1-1) ((auState d r p i α).2.2.2-1) := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    intro d r p i hz
    rw [auState] at hz ⊢
    rw [addUnits,lastExp]
    by_cases ht : t = .nil
    · subst t
      by_cases hb : b == .nil
      · cases p <;> simp [hb,auState] at hz
      · rw [if_neg hb,if_neg hb]
        exact ⟨by simp [auState],[[d,i-1,0]],by simp [auState,addUnits]⟩
    rw [if_neg (mt beq_iff_eq.mp ht)]
    by_cases hb : b == .nil
    · rw [if_pos hb] at hz ⊢
      rw [if_pos hb]
      cases p with
      | false =>
        obtain ⟨hl,Q,hq⟩ := ih ht d (d+1) true (i+1) hz
        exact ⟨hl,[d,i-1,0]::[d+1,i,0]::Q,by rw [hq];rfl⟩
      | true =>
        obtain ⟨hl,Q,hq⟩ := ih ht d (r+1) true (i+1) hz
        exact ⟨hl,[r+1,i,0]::Q,by rw [hq];rfl⟩
    rw [if_neg hb] at hz ⊢
    rw [if_neg hb]
    obtain ⟨hl,Q,hq⟩ := ih ht (d+2) (d+1) false (i+1) hz
    exact ⟨hl,([d,i-1,0]::bodyU b (d+1) i) ++ Q,by rw [hq,List.append_assoc]⟩

theorem body_col (b : Term) (d i : Nat) :
    ofL (bodyU b d i) = (d,i,1)::Groups.band (d+1) i (digits (peelOne b)) := by
  rw [← layout];rfl

theorem replay_standard (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) : Principal.standard (ofL (towerMatrix Y.1 (n+1))) := by
  obtain ⟨hl,Q,hq⟩ := last_unit Y.1 hn 0 0 false 1 hz
  let d := sR Y.1 - 1
  let i := sI Y.1 - 1
  have he' : sR Y.1 = d+1 := by change 2 ≤ sR Y.1 at hl;unfold d;omega
  change omegaIndexMatrix Y.1 = Q ++ bodyU (lastExp Y.1) d i at hq
  have hm : matrix Y = ofL Q ++ ofL (bodyU (lastExp Y.1) d i) := by rw [matrix,hq];exact List.map_append
  have hs : Principal.standard (expand (matrix X) (n+1+1)) :=
    ⟨.exp _ (standard X).1,expand_ne_SRO (standard X).1 _⟩
  rw [shape_row X Y he hn hz,hm,he'] at hs
  rw [TrioSucc.towerMatrix_lim_succ hn hz]
  have hh (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
  rw [hh,hh,ladder_eq,← matrix,hm]
  change Principal.standard (_ ++ ofL (bodyU (lastExp Y.1) d i))
  rw [he']
  refine replay (d := d) (k := i) (r := 1) ?_ ?_ ?_ hs
  · rw [body_col];rfl
  · rw [body_col];simp
  rintro (_|t) ht hl
  · omega
  rw [body_col] at hl ⊢
  exact band_min (Nat.lt_of_succ_lt_succ hl)

#print axioms replay_standard

theorem replay_raw (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) : TrioStdL (towerMatrix Y.1 (n+1)) := by
  have hs := replay_standard X Y he hn hz n
  obtain ⟨hl,Q,hq⟩ := last_unit Y.1 hn 0 0 false 1 hz
  let B := bodyU (lastExp Y.1) (sR Y.1 - 1) (sI Y.1 - 1)
  let C := ladder (sR Y.1) (sI Y.1-1) (n+1)
  change omegaIndexMatrix Y.1 = Q ++ B at hq
  have ht : toL (ofL (omegaIndexMatrix Y.1)) = omegaIndexMatrix Y.1 := congrArg Subtype.val (embed_eq Y)
  have hu : toL (ofL B) = B := by
    have hh := congrArg (List.drop Q.length) ht
    rw [hq] at hh
    rw [List.drop_left] at hh
    have hp : toL (ofL (Q ++ B)) = toL (ofL Q) ++ toL (ofL B) := by simp only [ofL,toL,List.map_append]
    rw [hp,show Q.length = (toL (ofL Q)).length by simp [ofL],List.drop_left] at hh
    exact hh
  have hc : toL (ofL C) = C := by
    unfold C ladder toL ofL
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  have hh : toL (ofL (towerMatrix Y.1 (n+1))) = towerMatrix Y.1 (n+1) := by
    have app (A B : List (List Nat)) :
        toL (ofL (A ++ B)) = toL (ofL A) ++ toL (ofL B) := by simp only [ofL,toL,List.map_append]
    rw [TrioSucc.towerMatrix_lim_succ hn hz,app,app,ht,hc,hu]
  apply (trioStdL_iff _).mpr
  rcases std_stts hs.1 with hh'|hh'
  · exact .inl (hh.symm.trans (by rw [hh'];rfl))
  exact .inr ⟨_,standard_bridge hh',hh.symm⟩

theorem tower_standard (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    TrioStdL (towerMatrix Y.1 n) := by
  by_cases hy : Y.1 = .nil
  · exact TrioSucc.trioStdL_towerMatrix X Y.1 he n (by simp [hy])
  cases hz : sZ Y.1 with
  | true => exact TrioSucc.trioStdL_towerMatrix X Y.1 he n (by simp [hz])
  | false =>
    cases n with
    | zero => exact TrioSucc.trioStdL_towerMatrix X Y.1 he 0 (by simp)
    | succ n => exact replay_raw X Y he hy hz n

#print axioms tower_standard
end Ytosk.Inverse.Index

import Inverse.IndexPair

/-! # Lifting the repeated marker through all preceding add units -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k : Nat}

variable {y : T}

structure Twin (M : Mat) (j : Nat) (a s y : T) : Prop where
  len : 1 < M.length
  root : col M 0 = (j*2,j,0)
  next : ∃ u, col M 1 = (j*2+1,j+1,u)
  later : ∀ {i}, 0 < i → i < M.length → j*2 < entry M 0 i
  lt : a < s
  value : ∀ {P N : Mat} {ρ : Valn}, N = P ++ M → Cons N ρ → ρ.v P.length = a →
    isOT a = true → Gap s y → ρ.o P.length = psi a (psi s y z) z

theorem Twin.last (hd : Placed 0 L) (a : T) (j n : Nat) :
    Twin (block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j L) j a
      (add a (unit L)) (tower (add a (unit L)) z (n+1)) := by
  refine ⟨by simp [part_eq,tailBlock],by rw [part_eq];rfl,⟨1,by rw [part_eq];rfl⟩,
    ?_,unit_gt hd a,?_⟩
  · intro i hi hi'
    rw [List.length_append,List.length_append] at hi'
    by_cases hv : i < (block j L ++ rail (j*2+2) (j+1) (n+1)).length
    · rw [← entry_take _ _ hv,List.take_left,show j*2+2 = (j+1)*2 by omega]
      apply (rise_rail hd j n a).later hi
      rwa [show (j+1)*2 = j*2+2 by omega]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hv)
    rw [Blocks.ent_right]
    rw [List.length_append,tailBlock,List.length_cons] at hi'
    cases k with
    | zero => exact Nat.lt_succ_self _
    | succ k => exact Nat.lt_of_succ_lt (band_min (by omega : k < (band (j*2+2) (j+1) L).length))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc,← List.append_assoc] at he
  obtain ⟨r,t,hu⟩ := make_pair he hd.1 hc
  exact hu.value hc hv ha hd rfl hg

theorem Twin.layer (he : M = (P ++ block j L) ++ N)
    (h : Twin N (j+1) a s y) (ht : Sound L) (hc : Cons M ρ) :
    Layer M 0 P.length j L ρ := by
  have hl : M.length = P.length + Layers.size 0 L + N.length := by simp [he,block_len,Nat.add_assoc]
  have hg : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hh (t : Nat) : col M (P.length + Layers.size 0 L + t) = col N t := by
    rw [he,← hg,Blocks.col_right]
  have hed (hi : P.length + Layers.size 0 L < M.length) :
      col M (P.length + Layers.size 0 L) = (2+j*2,j+1,0) := by
    rw [show col M (P.length + Layers.size 0 L) = col N 0 from hh 0]
    rw [h.root];congr 1;omega
  refine ⟨by omega,?_,?_,?_,hed,?_⟩
  · rw [he,List.append_assoc];exact Blocks.col_right _ _ 0
  · intro q hp hq
    have : q = 1 := by unfold span at hq;omega
    rw [this,he,List.append_assoc,Blocks.col_right];rfl
  · have he' : (P ++ headPair j).length = P.length + span 0 := by rw [List.length_append];rfl
    rw [← he']
    apply band_view _ _ _ ht hc
    · rw [show (P ++ headPair j).length + (pieces L).length = (P ++ block j L).length by
        rw [hg,he',Layers.size,Nat.add_assoc],he,List.take_left,block,List.append_assoc]
    · rw [he',Nat.add_assoc];exact Nat.le.intro hl.symm
    · rw [he',Nat.add_assoc];exact fun hi => e0_of_col (hed hi)
  intro t hlo hhi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
  rw [he,← hg,Blocks.ent_right,show 2+j*2 = (j+1)*2 by omega]
  exact h.later (by omega) (by omega)

theorem Twin.cons (h : Twin N (j+1) (add a (unit L)) s y) (hd : Placed 0 L) :
    Twin (block j L ++ N) j a s y := by
  have hb := alone hd j a
  refine ⟨by rw [List.length_append];have := hb.len;omega,?_,?_,?_,lt_trans (unit_gt hd a) h.lt,?_⟩
  · rw [← col_take _ (Nat.zero_lt_of_lt hb.len),List.take_left];exact hb.root
  · rw [← col_take _ hb.len,List.take_left];exact hb.next
  · intro i hi hi'
    by_cases hh : i < (block j L).length
    · rw [← entry_take _ _ hh,List.take_left];exact hb.later hi hh
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
    rw [Blocks.ent_right]
    cases k with
    | zero => rw [e0_of_col h.root];omega
    | succ k => exact lt_trans (by omega) (h.later (by omega) (by rw [List.length_append] at hi';omega))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc] at he
  have hh := Twin.layer he h hd.1 hc
  have hl : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hi : P.length + Layers.size 0 L+1 < M.length := by
    rw [he,List.length_append,hl];exact Nat.add_lt_add_left h.len _
  have ht := edge_value hh hc hv ha hd hi (by rw [← hl,he,Blocks.col_right,Nat.add_comm 1];exact h.next)
  have hv' := h.value he hc (by rw [hl,ht]) (isOT_add ha (single hd).1) hg
  rw [hl] at hv'
  exact hg.prepend hh hc hv ha hd (by omega) h.lt (unit_gt hd a).le hv'

theorem Twin.roots (h : Twin M 0 z s y) (hs : Std M) (hg : Gap s y) :
    Stack.Roots M (psi z (psi s y z) z) := by
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt h.len),fun _ hi hi' => h.later hi hi'⟩
  apply Stack.Roots.atom ⟨hg.ot,_,_,rfl⟩
  intro P ρ r hc _
  have hv : ρ.v P.length = z := by
    have he : col (P++M) P.length = (0,0,0) := (Blocks.col_right P M 0).trans h.root
    rw [(hc _ (by simp;have := h.len;omega : P.length < (P++M).length)).2,vRhs,if_pos (e1_of_col he)]
  rw [ha.roots_eq hs,List.map_singleton,Nat.add_zero,h.value (P := P) rfl hc hv rfl hg]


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

def repeated (M : Mat) (d i : Nat) (b : Term) (n : Nat) :=
  M ++ rail d i (n+1) ++ ofL (bodyU b (d-1) i)

theorem twin_units (n : Nat) (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = false →
      Twin (repeated (ofL (addUnits (j*2) r false (j+1) α))
        (auState (j*2) r false (j+1) α).1 ((auState (j*2) r false (j+1) α).2.2.2-1)
        (lastExp α) n) j a (add a (readTerm α)) (tower (add a (readTerm α)) z (n+1)) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a hs
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hn : b = .nil
    · subst b
      exact (Bool.noConfusion ((stay (hz.1 rfl) (j*2) (j*2+1) (j+2)).symm.trans hs))
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hn

    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    have he' : auState (j*2) r false (j+1) (.cons .nil b t) =
        auState ((j+1)*2) (j*2+1) false (j+2) t := by
      rw [auState,if_neg (mt beq_iff_eq.mp hn),show (j+1)*2 = j*2+2 by omega]
    rw [he'] at hs ⊢
    rw [hm]
    by_cases hnil : t = .nil
    · subst t
      have hh := Twin.last hd a j n
      rw [he] at hh
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil]
      rw [lastExp,if_pos (by simp),repeated,body_col,auState]
      dsimp only
      rw [show (j+1)*2 = j*2+2 by omega,show j*2+2-1 = j*2+1 by omega]
      exact hh
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) hs
    have hh := Twin.cons hf hd
    rw [he,combine hu] at hh
    rw [lastExp,if_neg (mt beq_iff_eq.mp hnil),repeated,List.append_assoc,List.append_assoc,← List.append_assoc (ofL _)]
    exact hh


theorem twin_roots (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) :
    Stack.Roots (ofL (towerMatrix Y.1 (n+1))) (readTerm (exbOT.step (trioSource X) (n+1)).1) := by
  have hs := (replay_standard X Y he hn hz n).1
  have ht : Twin (ofL (towerMatrix Y.1 (n+1))) 0 z (readTerm Y.1) (tower (readTerm Y.1) z (n+1)) := by
    have app (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
    rw [TrioSucc.towerMatrix_lim_succ hn hz,app,app,ladder_eq]
    simpa only [add_z_left] using twin_units n (allNil_of_state Y) Y.2.1 hn 0 0 z hz
  rw [step_value X Y he]
  exact ht.roots hs (step_gap X Y he n)

#print axioms twin_roots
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


theorem flat {ρ : Valn} {p : Nat} (hc : Cons M ρ) (hl : M.length = p+n+1)
    (hp : ∀ i ≤ n, col M (p+i) = (d+i,0,0)) (ho : isOT (tower z z (n+1)) = true) :
    ρ.o p = tower z z (n+1) := by
  induction n generalizing p d with
  | zero =>
    have hh : children M p = [] := by
      apply children_eq_of (by simp)
      intro i
      simp only [List.not_mem_nil,iff_false]
      rintro ⟨hi,h⟩
      have := par_lt _ _ _ _ h;omega
    have ht := hc p (by omega)
    rw [ht.1,oRhs,ht.2,vRhs,if_pos (show entry M 1 p = 0 from e1_of_col (hp 0 le_rfl)),hh,List.map_nil,sumN_nil]
    exact sf_ot ho
  | succ n ih =>
    have hi := (isOT_psi_iff.mp ho).2.1
    have h0 : col M p = (d,0,0) := hp 0 (Nat.zero_le _)
    have h1 : col M (p+1) = (d+1,0,0) := hp 1 (by omega)
    have he : ρ.o (p+1) = tower z z (n+1) := ih (d := d+1) (by omega) (by
      intro i hi
      rw [show p+1+i = p+(i+1) by omega,hp _ (by omega),show d+1+i = d+(i+1) by omega]) hi
    have hh : children M p = [p+1] := by
      apply children_eq_of (by simp)
      intro i
      rw [List.mem_singleton,par0_spec,e0_of_col h0]
      constructor
      · rintro ⟨hf,hg,_,hs⟩
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hg.le
        by_contra hne
        have hu := hs (p+1) (by omega) (by omega)
        rw [e0_of_col h1,e0_of_col (hp _ (by omega))] at hu;omega
      rintro rfl
      rw [e0_of_col h1]
      exact ⟨by omega,by omega,by omega,by intros;omega⟩
    have ht := hc p (by omega)
    rw [ht.1,oRhs,ht.2,vRhs,if_pos (e1_of_col h0),hh,List.map_singleton,cnt,
      if_neg (by simp [h1,bump]),if_neg (fun h => noUpgrade (e2_of_col h1) h.1),
      he,sumN_single hi]
    exact sf_ot ho

theorem tower_data (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    Principal.standard (ofL (towerMatrix Y.1 n)) ∧
    Stack.Roots (ofL (towerMatrix Y.1 n)) (readTerm (exbOT.step (trioSource X) n).1) := by
  by_cases hn : Y.1 = .nil
  · have he' : ofL (towerMatrix Y.1 n) = expand (matrix X) (n+2) := by
      rw [mapped,he,hn,TrioSucc.towerMatrix_zero]
    have hs : Principal.standard (ofL (towerMatrix Y.1 n)) := by
      rw [he'];exact ⟨.exp _ (standard X).1,expand_ne_SRO (standard X).1 _⟩
    refine ⟨hs,?_⟩
    have ho := (read_ot _).mpr (exbOT.step (trioSource X) n).2.1
    rw [hn] at hs
    rw [step_value X Y he,hn] at ho ⊢
    rw [towerMatrix,ladder_eq] at hs ⊢
    have ha : Atomic (rail 0 0 (n+2)) := by
      refine ⟨List.length_pos_iff.mp (by simp),fun i hi hi' => ?_⟩
      rw [e0_of_col (rail_col (by simpa using hi')),Nat.zero_add];exact hi
    apply Stack.Roots.atom ⟨ho,_,_,rfl⟩
    intro P ρ r hc _
    rw [ha.roots_eq hs.1,List.map_singleton,Nat.add_zero]
    exact congrArg (fun x => [x]) (flat (p := P.length) (n := n+1) (d := 0) hc
      (by simp;omega) (fun i hi => by rw [Blocks.col_right];exact rail_col (by omega)) ho)
  cases hz : sZ Y.1 with
  | true =>
    rw [TrioSucc.towerMatrix_pz hn hz,← he,← mapped,step_value X Y he]
    exact ⟨⟨.exp _ (standard X).1,expand_ne_SRO (standard X).1 _⟩,double_roots X Y he hn hz n⟩
  | false =>
    cases n with
    | zero =>
      rw [TrioSucc.towerMatrix_lim_zero hn hz,step_value X Y he]
      exact ⟨standard Y,roots Y hn⟩
    | succ n => exact ⟨replay_standard X Y he hn hz n,twin_roots X Y he hn hz n⟩

theorem tower_val (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    Val (ofL (towerMatrix Y.1 n)) (readTerm (exbOT.step (trioSource X) n).1) := by
  obtain ⟨hs,hr⟩ := tower_data X Y he n
  rw [← hr.value hs.1 hs.2]
  exact evaluate_val hs.1 hs.2

#print axioms tower_val
end Ytosk.Inverse.Index

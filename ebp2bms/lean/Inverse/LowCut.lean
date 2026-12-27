import Inverse.LowLimit

/-! # A complete inverse through psi_0(Omega_omega + psi_1(Omega_1)) -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {P M : Mat} {b : T}

theorem limit_expand (ha : Atomic P) (hi : SInvX (limit P)) (n : Nat) :
    expand (limit P) n = (List.range n).flatMap (fun k =>
      (diag P).map (fun c => (c.1+k*2,c.2))) := by
  have hlen := length P
  have hp := List.length_pos_iff.mpr ha.1
  have hr := (parents ha hi).2.2.2
  have he : (limit P).length - 1 = P.length+1 := by omega
  have ht : TRIO.srow (limit P) ((limit P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col (at_end P),e1_of_col (at_end P)]
    rfl
  have hx : par (limit P) (TRIO.srow (limit P) ((limit P).length - 1)) ((limit P).length - 1) =
      some 0 := by rwa [ht,he]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col (at_end P)] at this; contradiction) hx, ht,he]
  have hc (k : Nat) : TRIO.gcopy (limit P) 0 (P.length+1) 2 0 k =
      (diag P).map (fun c => (c.1+k*2,c.2)) := by
    apply List.ext_getElem (by simp [diag_len])
    intro j _ hj
    have hl : j < (diag P).length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (limit P) j = (diag P)[j] := by
      rw [← col_take _ hl,limit,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k*2,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col (at_end P),TRIO.gexp,TRIO.gcopies,hc]

theorem limit_step (ha : Atomic P) (hi : SInvX (limit P)) (n : Nat) :
    expand (limit P) (n+1) = put P (expand (limit P) n) := by
  rw [limit_expand ha hi,limit_expand ha hi, Nat.add_comm n 1, List.range_add,
    List.flatMap_append,List.flatMap_map,put,Groups.slice_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

theorem limit_kid (s : Graft.Seed P b) (h : Large P (Om one)) (hs : standard (limit P)) (n : Nat) :
    Tree (expand (limit P) n) (tower b n) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  induction n with
  | zero =>
    rw [limit_expand s.atomic hi]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have hh : standard (expand (limit P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [limit_step s.atomic hi] at hh ⊢
    exact build ih s (h.mono (val_lt_Om1 (Tower.val ih)).le) (tower_below _ _) hh

theorem limit_tree (s : Graft.Seed P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Tree (limit P) (ceiling b) := by
  have hr := limit_roots s h hs
  refine .node (tower b) hs.1 hs.2 hr (fun n _ => limit_kid s h hs n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← limit_fs_eq]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot (limit_cof b) _ hy hl
  rw [limit_fs_eq] at he
  exact ⟨n+1,he.le⟩

theorem limit_seed (s : Graft.Seed P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Graft.Seed (limit P) (lastArg b) ∧ Large (limit P) (Om one) := by
  have he := limit_raw s h hs
  have hl : Large (limit P) (Om one) := by
    unfold Large
    rw [he,lastArg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part (Om one) from List.mem_singleton.mp hq]
  exact ⟨⟨limit_atomic s.atomic,limit_tree s h hs,
    by rw [he]; exact isOT_app_of s.argOT (by decide : isOT (part (Om one)) = true) h,
    fun q hq => (part_le _).trans (hl q hq)⟩,hl⟩

def summit := limit highM.1

theorem summit_std : standard summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  exact ⟨std_take (Std.exp 2 h5) 4 (by decide),by decide⟩

theorem high_large : Large highM.1 (Om one) := by
  intro q hq
  change q ∈ [Lift.W] at hq
  rw [List.mem_singleton.mp hq]; decide

theorem summit_tree : Tree summit (ceiling Lift.W) :=
  limit_tree (Series.seed 0) high_large summit_std

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling Lift.W := by
  change readTerm a.1 ≤ evaluate summit ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : Powers.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex Powers.summit summit := by
    change TRIO.seqlex [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(3,0,0)] [(0,0,0),(1,1,1),(1,1,0),(2,1,0)]
    simp [TRIO.seqlex,TRIO.collt]
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes Powers.contains_high

theorem extends_powers {a : Term} (h : Powers.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Powers.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm (ceiling Lift.W)) = some summit := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + psi_1(Omega_1))"
  "拡張ブーフホルツの psi_0(W_w + psi_1(W_1)) 以下"
  "standard BM4 matrices through (000)(111)(110)(210)"
  "(000)(111)(110)(210) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling Lift.W ∨ ¬ TRIO.seqlex summit A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

#print axioms limit_seed
#print axioms summit_tree
#print axioms run_iff_rank
#print axioms rank_val
end Ytosk.Inverse.Low

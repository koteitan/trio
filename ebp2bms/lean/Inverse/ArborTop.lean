import Inverse.ArborDiagonal

/-! # Closing the entire interval through 000 111 210 210 -/
namespace Ytosk.Inverse.Canopy
open T Forest Graft Relation
open Stack (Tree Roots)
open Groups (liftBy)
open Principal (standard)
open BMRank (rank)
open Witness (highM)
open Normal (omega_ot)
open Mountain (Cargo)
open Dock (Result extend_range)
variable {D : trio.State} {M : Mat} {x : T} {S : Cargo}

theorem full_solved (h : Good (S ++ [(M,x)])) (he : D.1 = trunk (S ++ [(M,x)]))
    (ih : Scheme.Induct Shape D) : Scheme.Solved highM.1 Shape D (target (S ++ [(M,x)])) := by
  have hr : Roots D.1 (target (S ++ [(M,x)])) := by
    rw [he];exact h.roots (by simp) (he ▸ D.2)
  obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := h.pos _ (List.mem_append_right _ List.mem_cons_self)
  by_cases hz : col M (M.length-1) = (0,0,0)
  · have hc := (repeat_fs S ht hm hz).1
    refine (Scheme.solved_seq (P := highM.1) (by rw [he];simp [trunk,March.base]) hr hc ?_ ih)
    intro n
    have hs : standard (expand (trunk (S ++ [(M,x)])) (n+2)) := by
      rw [← he];exact (trio.step D _).2
    obtain ⟨t,hv,hl,hu⟩ := successor_window h ht hm hz (n+1)
    rw [he]
    exact ⟨t,hv,(hv.roots hs).ot,((Nested.increasing hc (Nat.lt_succ_self n)).trans hl).le,
      hu.trans_lt (omega_ot hr.ot hc _).2⟩
  have hc := (Tower.limit_cof ht hm hz).2
  obtain ⟨hl,hf⟩ := limit_fs S M hc
  have hu : D.1 = (trunk S ++ Port.core 1 0) ++ liftBy 2 M := by
    rw [he,end_eq,piece_eq,List.append_assoc]
  refine (Scheme.moving_solved (P := highM.1) ⟨by decide,hl,?_⟩ ht hm hz hu hr ih)
  intro n N hv
  have hn : N ≠ [] := by
    rintro rfl
    exact Normal.omega_pos hc n hv.eval.symm
  have ho := (omega_ot hr.ot hl (n+1)).1
  have eqt : fs (target (S ++ [(M,x)])) (natT (n+1)) = target (S ++ [(N,fs x (natT (n+1)))]) := by
    rw [hf,target_eq,target_eq]
  rw [eqt] at ho ⊢
  have hg : Good (S ++ [(N,fs x (natT (n+1)))]) := ⟨h.left.pos.snoc hv hn,ho⟩
  have eq : trunk S ++ Port.core 1 0 ++ liftBy 2 N = trunk (S ++ [(N,fs x (natT (n+1)))]) := by
    rw [end_eq,piece_eq,List.append_assoc]
  rw [eq]
  exact .full hg (by simp)

theorem complete (D : trio.State) {t : T} (h : Shape D.1 t) :
    Tree D.1 t ∧ Low.Range highM.1 D.1 := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Scheme.Induct Shape D := fun E hl _ hh _ =>
      (rec E (BMRank.rank_lt_iff.mp hl) hh).1
    generalize he : D.1 = A at h
    cases h with
    | @full S hg hn =>
      have hh : Scheme.Solved highM.1 Shape D (target S) := by
        clear rec
        induction S using List.reverseRecOn with
        | nil => contradiction
        | append_singleton S p _ =>
          obtain ⟨M,x⟩ := p
          exact full_solved hg he ih
      have hb : After.Base (trunk S) (total S) := by
        have ht := hh.1
        rw [he] at ht
        apply Fan.read_base (hg.read hn) ht
        exact fun _ hq => (show Lift.W ≤ Weak.Upper.threshold by decide).trans (hg.mem hq)
      rw [← he]
      have hv := Low.Range.seed hb.seed
      rw [← he] at hv
      refine ⟨hh.1,extend_range hh hv (Low.Range.refl _) ?_⟩
      exact fun E hl _ ht _ => (rec E (BMRank.rank_lt_iff.mp hl) ht).2
    | @tail S hg n =>
      by_cases hn : S = []
      · subst S
        exact ⟨Fan.line_tree n,(Fan.full_line n).2⟩
      have hs : standard (branch S n) := he ▸ D.2
      have ht : standard (trunk S) := by
        simpa [branch] using Sibling.take (i:=(trunk S).length) hs
      let E : trio.State := ⟨trunk S,ht⟩
      have hl : rank E < rank D := by
        rw [Peel.lex,he,branch]
        exact TRIO.seqlex_prefix (by simp [March.chain,Port.core]) _
      obtain ⟨ht',hr⟩ := rec E (BMRank.rank_lt_iff.mp hl) (.full hg hn)
      have hb : Result (trunk S) (total S) :=
        ⟨Fan.read_base (hg.read hn) ht' (fun _ hq =>
          (show Lift.W ≤ Weak.Upper.threshold by decide).trans (hg.mem hq)),hr⟩
      have hh := Arbor.line_result (u:=⟨S,hg⟩) hn hb n hs
      have hv : Certified (branch S n) := (Low.Range.seed hh.1.seed).1
      unfold Certified at hv
      rw [(hg.branch_roots n hs).value hs.1 hs.2] at hv
      exact ⟨hv,hh.2⟩

theorem tails : Tails := by
  intro D S n h he _ _
  have ht := (complete D (he.symm ▸ Shape.tail h n)).1
  unfold Certified
  rw [ht.eval];exact ht

theorem roof_tree : Tree roof.1 ceiling := roof_iff.mpr tails

theorem rank_all (D : trio.State) (hd : ¬ TRIO.seqlex roof.1 D.1) : BMRank.Correct D :=
  rank_iff.mp tails _ (le_of_not_gt (fun h => hd (Peel.lex.mp h)))

#print axioms complete
#print axioms tails
#print axioms roof_tree
#print axioms rank_all
end Ytosk.Inverse.Canopy

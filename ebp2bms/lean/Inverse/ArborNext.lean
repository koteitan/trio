import Inverse.ArborSearch

/-! # Extending a large root by 110 221 320 -/
namespace Ytosk.Inverse.Alternating
open T Levels Forest Graft
open Stack (Tree Roots)
open Normal (omega_ot feed Frame)
open Mountain (upper)
open Nested (Run Rep Bundle)
open Principal (standard)
open Witness (highM)
variable {P : Mat} {b : T} {D : trio.State}

theorem large_rep (h : Start P b) (hb : apex ≤ b) (n : Nat) :
    Rep P b (expand (limit P) (n+2)) (fs (ceiling b) (natT (n+1))) := by
  have hh : isOT (node 0 (upper (tower (n+1)))) = true := tower_ot (n+2)
  have hu : Run b (idx 0) 2 ((2,2,1)::stripe 3 (n+1))
      (upper (tower (n+1))) (upper (tower (n+1))) :=
    Bundle.nil.attach (stripe_run b (n+1) 3).body (isOT_arg hh) 0
  have hl := (under (n+1)).trans_le hb
  have ha := h.args hh (under _).le
  have he : psi z (feed z b 0 (upper (tower (n+1)))) z = fs (ceiling b) (natT (n+1)) := by
    rw [h.fs,result,if_neg hl.not_gt,feed,step_append hh ha (fun e => (hl.not_gt e).elim)];rfl
  have hn : b ≠ z := ((show z < apex by decide).trans_le hb).ne'
  have hf : Frame z b b 0 (upper (tower (n+1))) :=
    ⟨hh,by rw [he];exact (omega_ot h.ot (cof_ceiling _) _).1,ha,ha,
      fun _ e => (hl.not_gt e).elim,fun e => (hn e).elim⟩
  have hlink : Nested.Edge z b b 0 (upper (tower (n+1))) :=
    ⟨⟨fun e => (hn e).elim,.inl hf⟩,fun _ => rfl⟩
  refine ⟨_,_,(Run.attach (d:=1) (.root h.seed.tree.data.2.2.ot) hu hlink).body,?_,he.symm⟩
  rw [expand_limit,stripe_succ];rfl

theorem large_solved (h : Start P b) (hb : apex ≤ b) (he : D.1 = limit P) :
    Scheme.Solved P (Rep P b) D (ceiling b) := by
  have hh := data h (he ▸ D.2)
  refine Scheme.solved_seq (by rw [he];exact hh.1.1) (by rw [he];exact hh.2.2.1)
    (cof_ceiling b) ?_ (fun E _ _ hr ho => (Nested.resolve (D:=E) h.toBase hr ho).1)
  intro n
  rw [he]
  obtain ⟨ho,hl⟩ := omega_ot h.ot (cof_ceiling _) (n+1)
  exact ⟨_,large_rep h hb n,ho,(fs_mono _ _).le,hl⟩

theorem large_range (h : Start P b) (hb : apex ≤ b) (he : D.1 = limit P)
    (hp : Low.Range highM.1 P) : Low.Range highM.1 D.1 := by
  have hs := large_solved h hb he
  refine Dock.extend_range hs ⟨by unfold Certified;rw [hs.1.eval];exact hs.1,?_⟩ hp
    (fun E _ _ hr ho => Nested.range (D:=E) h.toBase hr ho)
  rw [he];exact (data h (he ▸ D.2)).2.1

#print axioms large_solved
end Ytosk.Inverse.Alternating

namespace Ytosk.Inverse.Canopy
open T Levels Forest Graft
open Witness (highM)
open Stack (Tree)
open Groups (liftBy)

theorem roof_ready : Snoc.Ready roof.1 :=
  ⟨by unfold Certified;rw [roof_tree.eval];exact roof_tree,by decide⟩

theorem full_range : Low.Range highM.1 roof.1 := by
  have hv (i : Nat) : Shape (expand roof.1 (i+1)) (evaluate (expand roof.1 (i+1))) := by
    cases i with
    | zero =>
      rw [show expand roof.1 1 = branch empty.1 0 by decide,
        (empty.2.branch_roots 0 (by exact Locate.accepts_iff.mp (by decide))).value
          (Locate.accepts_iff.mp (by decide)).1 (Locate.accepts_iff.mp (by decide)).2]
      exact .tail empty.2 0
    | succ i =>
      let M := expand roof.1 (i+1)
      obtain ⟨ht,hl⟩ := roof_tree.child (by decide) (i+1)
      have hm : M ≠ [] := by
        change expand (cap stem 2) (i+1) ≠ []
        rw [Pier.cap_step (A:=stem) (d:=2) parent roof.2]
        simp [stem]
      let S := [(M,evaluate M)]
      have hg : Good S := by
        refine ⟨?_,?_⟩
        · intro p hp;rw [List.mem_singleton.mp hp];exact ⟨ht,hm⟩
        rw [show total S = _ from total_cons _ _ _,show total [] = z from rfl,app_z_right]
        exact unit_ot ht hl
      have he : expand roof.1 (i+2) = trunk S := by
        change expand (cap stem 2) (i+1+1) = _
        rw [Pier.cap_step (A:=stem) (d:=2) parent roof.2]
        rw [trunk,show entries 1 0 S = _ from entries_cons _ _ _ _ [],show entries 1 0 [] = [] from rfl,
          List.append_nil];rfl
      have hs : Principal.standard (trunk S) := he ▸ (show Principal.standard
        (expand roof.1 (i+2)) from (trio.step roof _).2)
      rw [he,hg.val (by simp [S]) hs]
      exact .full hg (by simp [S])
  exact Dock.extend_range (Scheme.cap_solved (P:=highM.1) (by decide) roof_tree hv)
    roof_ready (Low.Range.refl _) (fun E _ _ hh _ => (complete E hh).2)

theorem large : Alternating.Start roof.1 (fruit (Om one)) := by
  have ha : Atomic roof.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl;change i < 4 at hl;interval_cases i <;> decide
  refine ⟨⟨⟨ha,roof_tree,roof_ready.2,?_⟩,by decide⟩,?_,.inr (by decide)⟩
  · rw [show Snoc.arg roof.1 = fruit (Om one) by decide]
    intro q hq;rw [List.mem_singleton.mp hq];decide
  unfold Low.Large
  rw [show Snoc.arg roof.1 = fruit (Om one) by decide]
  intro q hq;rw [List.mem_singleton.mp hq];decide

def nextRoof : trio.State := ⟨Alternating.limit roof.1,Locate.accepts_iff.mp (by decide)⟩
def nextCeiling := Alternating.ceiling (fruit (Om one))

theorem next_tree : Tree nextRoof.1 nextCeiling :=
  (Alternating.large_solved (D:=nextRoof) large (by decide) rfl).1

theorem next_range : Low.Range highM.1 nextRoof.1 :=
  Alternating.large_range large (by decide) rfl full_range

#print axioms full_range
#print axioms next_tree
#print axioms next_range
end Ytosk.Inverse.Canopy

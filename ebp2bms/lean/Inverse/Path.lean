import Inverse.Cascade
import Inverse.Directions

/-! # The first three decisions of the inverse search -/
namespace Ytosk.Inverse.Third
open T Markers Relation
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

variable {k n m : Nat} {x : T}

theorem lower (k n m : Nat) : seq k n < term k (n+1) (m+1) := by
  induction n with
  | zero =>
    rw [term_succ,term_zero,seq]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(by decide : two < Om one).trans (high_gt k m)⟩))
  | succ n ih =>
    rw [seq,term_succ]; exact F_lt _ ih

theorem above (k n m : Nat) : evaluate (expand SRO k) < term k (n+1) (m+1) := by
  have he : F k one < term k (n+1) (m+1) := by
    rw [term_succ]; exact F_lt _ (term_pos _ _ _)
  refine lt_of_le_of_lt ?_ he
  cases k with
  | zero => decide
  | succ k => exact (eval_top k).le

theorem strict (k n : Nat) : StrictMono fun m => evaluate (C k n m).1 := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [formula (first k)]
  cases m with
  | zero =>
    rw [zero_step (first k)]
    cases n with
    | zero => rw [Markers.empty]; exact (by decide : z < one).trans (term_pos _ _ _)
    | succ n => rw [Markers.value]; exact lower _ _ _
  | succ m => rw [formula (first k)]; exact term_mono k _ (Nat.lt_succ_self _)

theorem path (h0 : evaluate (expand SRO k) < x)
    (h1 : evaluate (B k n).1 < x) (h2 : evaluate (C k n m).1 < x)
    (h3 : x ≤ evaluate (C k n (m+1)).1)
    {l : Nat} (hl : max k (max n m)+2 ≤ l) :
    searchFrom x SRO (l+3) = searchFrom x (C k n (m+1)).1 l := by
  have hb := h3.trans_lt (descent _ _ _)
  have ha : x < evaluate (A k).1 := hb.trans (direct_step k (n+1))
  have hA : nextIndex x SRO (l+3) = some (k+1) := by
    refine Markers.next (by omega) ha.le ?_
    intro i hi
    have ht : StrictMono (fun j => evaluate (expand SRO j)) :=
      strictMono_nat_of_lt_succ Search.base_lt
    exact (ht.monotone (show i ≤ k by omega)).trans_lt h0
  have hB : nextIndex x (A k).1 (l+2) = some (n+1) := by
    refine Markers.next (by omega) hb.le ?_
    intro i hi
    change evaluate (B k i).1 < _
    cases i with
    | zero => rw [Markers.empty]; exact (z_le _).trans_lt h1
    | succ i =>
      cases n with
      | zero => omega
      | succ n =>
        rw [Markers.value] at h1 ⊢
        exact ((grows k).monotone (by omega : i+1 ≤ n+1)).trans_lt h1
  have hC : nextIndex x (B k (n+1)).1 (l+1) = some (m+1) := by
    refine Markers.next (by omega) h3 ?_
    intro i hi
    exact ((strict k n).monotone (by omega : i ≤ m)).trans_lt h2
  rw [searchFrom,if_neg (fun e => e.1 rfl),hA]
  change searchFrom _ (A k).1 (l+2) = _
  rw [searchFrom,if_neg (fun e => ha.ne e.2.symm),hB]
  change searchFrom _ (B k (n+1)).1 (l+1) = _
  rw [searchFrom,if_neg (fun e => hb.ne e.2.symm),hC]; rfl

theorem hits (k n m : Nat) :
    ∃ a : exbOT.State, readTerm a.1 = term k (n+1) (m+1) ∧
      Criterion.Hit a (C k n (m+1)) := by
  have ho := (valid k (n+1) (m+1)).1
  have hx : term k (n+1) (m+1) < Om one := by
    rw [term_succ]; exact psi_lt_psi.mpr (.inl (by decide : z < one))
  let a : exbOT.State := ⟨writeTerm (term k (n+1) (m+1)),
    (read_ot _).mp (by rw [read_write]; exact ho),
    (read_lt _ _).mp (by rw [read_write]; exact hx)⟩
  have ha : readTerm a.1 = term k (n+1) (m+1) := read_write _
  refine ⟨a,ha,max k (max n m)+2+3,?_⟩
  have he := strict k n (Nat.lt_succ_self m)
  have hg : evaluate (B k n).1 < evaluate (C k n (m+1)).1 := by
    rw [← zero_step (first k)]
    exact strict k n (Nat.zero_lt_succ _)
  unfold search
  rw [ha,← formula (first k),path (by rw [formula (first k)]; exact above _ _ _) hg he le_rfl le_rfl,
    searchFrom,if_pos ⟨(C k n (m+1)).2.2,rfl⟩]

theorem pass {a : exbOT.State} (h : Criterion.Hit a (B k (n+1))) :
    Criterion.Test a (B k (n+1)) := by
  have hv := val_unique h.sound (evaluate_val (B k (n+1)).2.1 (B k (n+1)).2.2)
  intro b hb d
  have hl := (read_lt _ _).mpr hb
  rw [hv] at hl
  obtain ⟨m,hm,hm'⟩ := cofinal k n ((read_ot _).mpr b.2.1) hl d
  obtain ⟨c,hc,hh⟩ := hits k n m
  rw [← formula (first k)] at hc
  refine ⟨c,_,hh,Term.le_iff_lt_or_eq.mpr (.inl ((read_lt _ _).mp ?_)),(read_lt _ _).mp ?_,
    Criterion.not_lex (BMRank.le (expansion_reach (B k (n+1)) (show d ≤ m+1 by omega)))⟩
  · rw [hc]; exact hm'.trans (strict k n (Nat.lt_succ_self m))
  rw [hc,hv]; exact descent _ _ _

theorem test_iff : Forest.Complete ↔
    ∀ (a : exbOT.State) (D : trio.State), Criterion.Hit a D →
      Powers.ceiling < readTerm a.1 → (∀ k, D ≠ A k) →
      (∀ k n, D ≠ B k (n+1)) → Criterion.Test a D := by
  refine ⟨fun h a D hh _ _ _ => Criterion.pass_iff.mpr h _ _ hh,
    fun h => Markers.test_iff.mpr ?_⟩
  intro a D hh hl hn
  by_cases he : ∃ k n, D = B k (n+1)
  · obtain ⟨k,n,rfl⟩ := he
    exact pass hh
  exact h a D hh hl hn (by push Not at he; exact he)


open Forest (valuation ix)

theorem push_data {M : Mat} {ρ : Valn} (ha : Forest.Atomic M) (hs : SInvX M)
    (d : Stable k x) (hv : ∀ τ, Cons M τ → τ.o 0 = x) (hc : Cons (push k M) ρ) :
    ρ.o 0 = F k x ∧ sumN ((children (push k M) 0).map (cnt (push k M) ρ 0)) = tw x (k+1) := by
  refine ⟨push_root ha hs d hv hc,?_⟩
  have hw := Shift.base hs
  have he := hv _ (Shift.inner hw (Shift.inner (Shift.shift hw)
    (Shift.inner (Shift.shift (Shift.shift hw)) hc)))
  apply d.argument (push_frame k ha hs) hc
  simpa [Graft.inside,ix,chunk] using he

theorem argument (k n : Nat) : isOT (Snoc.arg (B k (n+1)).1) = true := by
  have hs := (B k (n+1)).2
  have hc := Forest.consistent hs.1 hs.2
  unfold Snoc.arg
  generalize valuation (B k (n+1)).1 = ρ at *
  cases n with
  | zero =>
    rw [B_one,chunk] at hc ⊢
    exact (base_terms (β := w2) (.inr ⟨by unfold width; omega,rfl⟩) (by unfold width; omega) hc).2
  | succ n =>
    have hs' := (B k (n+1)).2
    have d : Stable k (seq k (n+1)) :=
      ⟨⟨(seq_ot _ _).1,_,_,rfl⟩,seq_pos _ _,fixed k n 0,(seq_ot k (n+2)).1⟩
    rw [B_succ] at hc ⊢
    rw [(push_data (B_atomic k n) ((sInvX_std' hs'.1).resolve_left hs'.2)
      d (fun _ => root_val) hc).2]
    exact tw_ot d.single.1 _

theorem ready (k n : Nat) (h : Forest.Earlier (B k (n+1))) : Snoc.Ready (B k (n+1)).1 := by
  refine ⟨Forest.certify h (B_atomic k n) ?_ (all_bounds _ _),argument _ _⟩
  rw [Markers.formula k n]; exact (seq_ot _ _).1

theorem complete_of_core (h : ∀ D : trio.State, Forest.Earlier D → Limit.Core D →
    (∀ k, D ≠ A k) → (∀ k n, D ≠ B k (n+1)) → Snoc.Ready D.1) : Forest.Complete := by
  apply Markers.complete_of_core
  intro D ih hd hn
  by_cases he : ∃ k n, D = B k (n+1)
  · obtain ⟨k,n,rfl⟩ := he
    exact ready k n ih
  exact h D ih hd hn (by push Not at he; exact he)

#print axioms path
#print axioms hits
#print axioms pass
#print axioms test_iff
#print axioms complete_of_core
end Ytosk.Inverse.Third

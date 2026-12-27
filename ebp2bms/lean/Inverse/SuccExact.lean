import Inverse.SuccInterval

/-! # Exact criterion for the one-column extension of a copy -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Locate
theorem simple_of_plain (h : Plain (readTerm X.1)) : Simple X := by
  rcases h with he|⟨u,he⟩
  · left;exact read_inj (show readTerm X.1 = readTerm .nil from he)
  have ht : X.1 = (writeTerm u).addT Term.t1 := by
    apply read_inj
    rw [he,Locate.Fan.read_add,read_write];rfl
  right;rw [ht,dom_addT_t1]

theorem end_lt (h : x < a) (n j : Nat) : endValue a x n j < original a n j := by
  induction j with
  | zero => exact psi_lt_psi_z_iff.mpr (.inl h)
  | succ j ih =>
    rw [end_step,next_original]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih _⟩)

theorem limit_short (h : ¬ Simple X) (n j : Nat) :
    evaluate (tip X n j).1 < readTerm (exbOT.step (source X n) j).1 := by
  obtain ⟨x,hx,hu,he⟩ := tip_value X
  have hl := hx.le.lt_of_ne (fun e => h (simple_of_plain X (e ▸ hu)))
  rw [he,actual]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (end_lt hl n j) _⟩)

theorem tip_iff (n j : Nat) :
    Val (tip X n j).1 (readTerm (exbOT.step (source X n) j).1) ↔ Simple X := by
  refine ⟨fun hv => by_contradiction fun h => ?_,fun hs => (simple_hit X hs n j).sound⟩
  exact (limit_short X h n j).ne
    (val_unique (evaluate_val (tip X n j).2.1 (tip X n j).2.2) hv)

theorem search_iff (n j : Nat) :
    run (exbOT.step (source X n) j).1 (budget (tip X n j).1.length) = some (tip X n j).1 ↔ Simple X :=
  ⟨fun h => (tip_iff X n j).mp (Locate.sound h).2,
    fun hs => Locate.run_iff.mp (simple_hit X hs n j)⟩

theorem limit_interval (h : ¬ Simple X) (n j : Nat) {D : trio.State}
    (hd : Hit (exbOT.step (source X n) j) D) :
    BMRank.rank (tip X n j) < BMRank.rank D ∧ BMRank.rank D < BMRank.rank (copy X n (j+1)) := by
  obtain ⟨a,ha⟩ := tip_hit X n j
  obtain ⟨b,hb⟩ := copy_hit X n (j+1)
  rw [Peel.lex,Peel.lex,ha.lex hd,hd.lex hb,← OmegaTower.hit_eval ha,← OmegaTower.hit_eval hb,copy_eq]
  exact ⟨limit_short X h n j,(raw_between X n j).2⟩

#print axioms tip_iff
#print axioms search_iff
#print axioms limit_interval
end Ytosk.Inverse.Index.SuccTower

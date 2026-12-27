import Inverse.LocateClosed

/-! # Actual exbOT brackets at all the SRO markers -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top F chunk push)
open Continuity Stack
open BMRank (rank)
variable {x : T}
namespace Marker
open Common (marker)

theorem tower_domain (m : Nat) (X : Term) :
    (writeTerm (tw one (m+1))).dom = Term.tW ∧
    readTerm ((writeTerm (tw one (m+1))).fs X) = tw (readTerm X) m := by
  induction m with
  | zero =>
    change (Term.cons Term.t1 .nil .nil).dom = _ ∧
      readTerm ((Term.cons Term.t1 .nil .nil).fs X) = _
    rw [Term.fs_psi_nil_of_one (by rfl)]
    exact ⟨rfl,rfl⟩
  | succ m ih =>
    have hn : (writeTerm (tw one (m+1))).dom ≠ .nil := by rw [ih.1];decide
    have hs : (writeTerm (tw one (m+1))).dom ≠ Term.t1 := by rw [ih.1];decide
    rw [tw,writeTerm,writeTerm,Term.dom_psi_nil_of_lim hn hs,Term.fs_psi_nil_of_lim hn hs]
    exact ⟨ih.1,by rw [Term.psi,readTerm,ih.2];rfl⟩

def stage (k n : Nat) := readTerm (exbOT.step (Common.marker k) n).1
def arg (k : Nat) := writeTerm (tw one (k+2))

theorem stage_eq (k n : Nat) :
    stage k n = F k (readTerm (Term.tower .nil (arg k) n)) := by
  have hd : (arg k).dom = Term.tW := (tower_domain (k+1) .nil).1
  have hn : (arg k).dom ≠ .nil := by rw [hd];decide
  have hs : (arg k).dom ≠ Term.t1 := by rw [hd];decide
  have hw : (arg k).dom ≠ Term.tw := by rw [hd];decide
  have hl : ¬ (arg k).dom < Term.cons .nil (arg k) .nil := by
    rw [hd,← read_lt];exact (val_lt_Om1 (Common.marker_val k)).not_gt
  have he := Term.dom_psi_of_case4 hn hs hw hl
  change readTerm (Term.fs (.cons .nil (arg k) .nil) (Term.idx (.cons .nil (arg k) .nil) n)) = _
  rw [Term.idx,he,if_neg (by decide),Term.fs_numeral hn hs hw hl,hd]
  have hz : Term.fs (Term.subOf Term.tW) .nil = .nil := by
    change Term.fs (.cons .nil .nil .nil) .nil = _
    rw [Term.fs];rfl
  rw [hz,Term.psi,readTerm]
  exact congrArg (fun t => psi z t z) (tower_domain (k+1) _).2

theorem start (k : Nat) : stage k 0 = F k one := stage_eq k 0

theorem next (k n : Nat) : stage k (n+1) = F k (stage k n) := by
  rw [stage_eq,Term.tower,Term.psi,readTerm,stage_eq k n]
  exact congrArg (F k) (congrArg (fun t => psi z t z) (tower_domain (k+1) _).2)

theorem fixed (k : Nat) (hx : one ≤ x) (ho : isOT (F k x) = true) : q (F k x) = F k x := by
  have ht : one ≤ tw x k := by
    have hh (i : Nat) : one ≤ tw x i := by
      induction i with
      | zero => exact hx
      | succ i ih => exact (psi_lt_psi.mpr (.inl ((by decide : z < one).trans_le ih))).le
    exact hh k
  have he : ¬ tw x (k+1) < Om one := by
    rw [tw];exact (le_psi_sub ht).not_gt
  have hl : ¬ F k x < E0 := by intro hg;exact he (lt_E0_iff.mp hg).2
  have hv : omega (F k x) = F k x := by
    rw [Markers.F,omega_big ho hl]
    have hh : split (tw x (k+1)) (psi (succ z) z z) = (tw x (k+1),z) := by
      rw [tw,split,if_neg (show ¬ lt (psi (tw x k) z z) (psi (succ z) z z) = true from he)];rfl
    rw [hh];simp only [if_true,app_z_right]
  have hp : one < F k x := (show one < E0 by decide).trans_le (le_of_not_gt hl)
  rw [q,hv,show add one (F k x) = F k x from absorb hp,hv]

theorem stage_fixed (k n : Nat) : q (stage k n) = stage k n := by
  have ho : isOT (stage k n) = true := (read_ot _).mpr (exbOT.step (Common.marker k) n).2.1
  rw [stage_eq] at ho ⊢
  apply fixed _ _ ho
  apply one_le_of_ne_z
  cases n <;> rw [Term.tower] <;> simp [readTerm]

def base : Nat → Mat
  | 0 => [(0,0,0),(1,1,0)]
  | k+1 => (A k).1

theorem initial (k : Nat) : Trace k (base k) ∧ evaluate (base k) = stage k 0 := by
  rw [start]
  cases k with
  | zero =>
    have hs : standard (base 0) := accepts_iff.mp (by decide)
    exact ⟨Fan.trace (D := ⟨_,hs⟩) _ (by
      intro h;exact (by decide : Search.lex Fan.summit.1 (base 0) ≠ true) (Search.lex_iff.mpr h)),by decide⟩
  | succ k =>
    rw [base,Markers.eval_top]
    exact ⟨by rw [← whole];exact Trace.initial (by unfold Markers.width;omega),rfl⟩

theorem traces (k n : Nat) : Trace k (Trace.nest k n (base k)) ∧
    evaluate (Trace.nest k n (base k)) = stage k n := by
  induction n with
  | zero => exact initial k
  | succ n ih =>
    have ht := ih.1.lift
    have hh := ih.1.value ht.line.last.std
    rw [ih.2,stage_fixed,← next] at hh
    rw [Trace.nest,Function.iterate_succ_apply']
    exact ⟨ht,hh⟩

theorem closed (k : Nat) : Closed (Common.marker k) (A k) := by
  constructor
  · rintro _ ⟨_,n,rfl⟩
    obtain ⟨ht,he⟩ := traces k n
    refine ⟨⟨_,ht.line.last.std⟩,?_⟩
    change Found (compareTerm (stage k n)) _
    rw [← he];exact ht.found
  rintro _ ⟨_,n,rfl⟩
  exact second k n


def image (k n : Nat) : trio.State := ⟨_,(traces k n).1.line.last.std⟩

theorem hit (k n : Nat) : Hit (exbOT.step (Common.marker k) n) (image k n) := by
  change Found (compareTerm (stage k n)) _
  rw [← (traces k n).2];exact (traces k n).1.found

theorem between (k n : Nat) :
    TRIO.seqlex (B k n).1 (image k n).1 ∧ TRIO.seqlex (image k n).1 (B k (n+1)).1 := by
  induction n with
  | zero =>
    change TRIO.seqlex (B k 0).1 (base k) ∧ TRIO.seqlex (base k) (B k 1).1
    rw [Markers.B_zero,Markers.B_one]
    cases k with
    | zero => exact ⟨Search.lex_iff.mp (by decide),Search.lex_iff.mp (by decide)⟩
    | succ k =>
      rw [base,← whole,chunk]
      refine ⟨TRIO.seqlex_nil_iff.mpr (List.length_pos_iff.mp (by simp)),?_⟩
      have hh : 1+3*(k+1) < Markers.width (k+1) := by unfold Markers.width;omega
      have hq := (List.take_append_drop (1+3*(k+1)) (Mlen (Markers.width (k+1))))
      rw [Mlen_take hh.le] at hq
      exact hq ▸ TRIO.seqlex_prefix (List.length_pos_iff.mp
        (by rw [List.length_drop,Mlen_length];omega)) _
  | succ n ih =>
    have he : (image k (n+1)).1 = push k (image k n).1 := Function.iterate_succ_apply' ..
    rw [he,Markers.B_succ,Markers.B_succ k (n+1),Peel.compare,Peel.compare]
    exact ih

theorem bracket (k n : Nat) :
    rank (B k n) < rank (image k n) ∧ rank (image k n) < rank (B k (n+1)) :=
  ⟨Peel.lex.mpr (between k n).1,Peel.lex.mpr (between k n).2⟩

theorem no_match (k n m : Nat) : ¬ Hit (exbOT.step (Common.marker k) n) (B k m) := by
  intro h
  have he := (hit k n).unique h
  have hh := bracket k n
  rw [he] at hh
  rcases le_or_gt m n with hm|hm
  · exact hh.1.not_ge (BMRank.le (expansion_reach (A k) hm))
  exact hh.2.not_ge (BMRank.le (expansion_reach (A k) hm))

theorem raw_between (k n : Nat) :
    TransGen (bmsAllL 2).Rel (embed (image k n)) ((bmsAllL 2).step (embed (A k)) n) ∧
    TransGen (bmsAllL 2).Rel ((bmsAllL 2).step (embed (A k)) n) (embed (image k (n+1))) := by
  have he : (bmsAllL 2).step (embed (A k)) n = embed (B k (n+1)) :=
    (expand_bridge (A k).2.1 n).symm
  rw [he]
  have go (D E : trio.State) (h : rank D < rank E) :
      TransGen (bmsAllL 2).Rel (embed D) (embed E) := by
    have hh := embed_reach (BMRank.rank_lt_iff.mp h).to_reflTransGen
    rcases reflTransGen_iff_eq_or_transGen.mp hh with e|e
    · exact (h.ne (congrArg rank (embed_injective e.symm))).elim
    exact e
  exact ⟨go _ _ (bracket k n).2,go _ _ (bracket k (n+1)).1⟩

#print axioms closed
#print axioms traces
#print axioms no_match
#print axioms raw_between
end Marker
end Ytosk.Inverse.Locate

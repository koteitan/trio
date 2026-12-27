import Inverse.VaultCases

/-! # Characterizing the interval up to the next marker -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Index.Strip (Barrier Near near_iff bridge_of full_rank)

theorem marker_read (k : Nat) : readTerm (Common.marker k).1 = Markers.top k := read_write _

theorem critical (k : Nat) : Width.critical (readTerm (Common.marker k).1) = true := by
  rw [marker_read,Width.critical_iff]
  refine ⟨(show Grove.Diagonal.ceiling < Markers.top 0 by decide).trans_le
    (monotone.monotone (Nat.zero_le k)),_,rfl,?_⟩
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (show Width.floorTerm < Inlay.arg by decide).trans (larger k)

structure Gap (D : trio.State) (x : T) (k : Nat) : Prop where
  fill : ∀ B : trio.State, ∀ a : exbOT.State,
    TRIO.seqlex D.1 B.1 → TRIO.seqlex B.1 (A k).1 → Candidate k B →
    Width.critical (readTerm a.1) = true → x < readTerm a.1 → readTerm a.1 ≤ Markers.top k →
    (∀ b, exbOT.Rel b a → x < readTerm b.1 → Near D B b) →
      readTerm a.1 < Markers.top k ∧ (Near D B a ∨ Val B.1 (readTerm a.1))

theorem earlier (h : Complete) (D : trio.State) : Earlier D :=
  Index.Shield.localize (fun A _ _ _ _ => BMRank.complete_iff.mp h A)

theorem gap_of (h : Complete) (lo : Barrier D x) (k : Nat) : Gap D x k := by
  constructor
  intro B a hd hb _ hc hx hy ht
  refine ⟨hy.lt_of_ne ?_,bridge_of lo (earlier h (A k)) B a hd hb hc hx hy ht⟩
  intro he
  have hm : a = Common.marker k := by
    apply Subtype.ext
    rw [← write_read a.1,he];rfl
  subst a
  have hh := full_rank lo (Peel.lex.mpr hd) (earlier h B) ht
  exact (Peel.lex.mpr hb).not_ge
    (((Common.pair_of_complete h _ _).mpr (Common.marker_val k)).le.trans hh)

theorem Gap.cross (h : Gap D x k) (lo : Barrier D x) (hD : Earlier D)
    (hstart : rank (Snoc.first k) < rank D) (hlow : x < Markers.top k) : Earlier (A k) := by
  apply Index.Shield.localize
  intro B hl ih hp hu
  rcases lt_trichotomy (rank B) (rank D) with hd|hd|hd
  · exact BMRank.of_tree (A := B) (hD _ (BMRank.rank_lt_iff.mp hd))
  · rw [Common.injective hd]
    apply BMRank.of_tree
    unfold Certified;rw [lo.value];exact lo.tree hD
  rcases cases_at hp ih (hstart.trans hd) hl with hh|hB
  · exact hh
  obtain ⟨a,he,hc,_⟩ := Width.candidate hp ih hu
  have hx : x < readTerm a.1 := by
    rw [← BMRank.value_lt lo.ot ((read_ot _).mpr a.2.1),← lo.correct hD,BMRank.value,write_read,← he]
    exact hd
  have hy : readTerm a.1 < Markers.top k := by
    by_contra! hn
    rw [← marker_read] at hn
    have hh := (BMRank.value_le ((read_ot _).mpr (Common.marker k).2.1) ((read_ot _).mpr a.2.1)) hn
    rw [BMRank.value,BMRank.value,write_read,write_read,← he] at hh
    have ha := h.fill B (Common.marker k) (Peel.lex.mp hd) (Peel.lex.mp hl) hB (critical k)
      (by rw [marker_read];exact hlow) (marker_read k).le (by
        intro b hb hb'
        rw [near_iff lo hd ih hb']
        exact (Term.val_lt_val b.2.1 (Common.marker k).2.1 (Term.exbOT_Rel_lt hb).2.2).trans_le hh)
    exact ha.1.ne (marker_read k)
  have hh := h.fill B a (Peel.lex.mp hd) (Peel.lex.mp hl) hB hc hx hy.le (by
    intro b hb hb'
    rw [near_iff lo hd ih hb',he]
    exact Term.val_lt_val b.2.1 a.2.1 (Term.exbOT_Rel_lt hb).2.2)
  exact Width.conclude he (hh.2.resolve_left (fun hn => ((near_iff lo hd ih hx).mp hn).ne he.symm))

#print axioms Gap.cross
end Ytosk.Inverse.Vault.Replay

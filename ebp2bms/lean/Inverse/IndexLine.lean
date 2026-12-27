import Inverse.IndexAnchor

/-! # Every prefix of omegaIndexMatrix is readable, in strictly increasing order -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

open Locate

theorem initial (hl : Line 0 N) (hp : M <+: N) : Line 0 M ∧ evaluate M ≤ evaluate N := by
  obtain ⟨L,rfl⟩ := hp
  constructor
  · simpa using hl.take M.length
  cases L with
  | nil => simp
  | cons c L =>
    have hh := hl.inc (show M.length < (M ++ c::L).length by simp)
    rw [List.take_left] at hh
    exact hh.le

theorem mapped (n : Nat) :
    expand (matrix X) (n+1) = ofL (expandRL 3 n (omegaIndexMatrix X.1)) := by
  have he : toL (matrix X) = omegaIndexMatrix X.1 := congrArg Subtype.val (embed_eq X)
  have hh : toL (expand (matrix X) (n+1)) = expandRL 3 n (toL (matrix X)) :=
    congrArg Subtype.val (expand_bridge (standard X).1 n)
  rw [← he,← hh,ofL_toL]

theorem nonempty (hn : X.1 ≠ .nil) : matrix X ≠ [] :=
  List.length_pos_iff.mp (Nat.zero_lt_of_lt (read (allNil_of_state X) X.2.1 hn).len)

theorem live_of (hn : X.1 ≠ .nil) : Locate.live (matrix X) := by
  have h : Reads (matrix X) 0 0 z (readTerm X.1) := read (allNil_of_state X) X.2.1 hn
  have hl : 1 < (matrix X).length := h.len
  have hh : 0 < entry (matrix X) 0 ((matrix X).length-1) := h.later (by omega) (by omega)
  intro he
  rw [e0_of_col he] at hh
  exact lt_irrefl _ hh

theorem covers (hd : Term.dom X.1 = Term.tw) (n : Nat) :
    ∃ Y : exbE0.State, Y.1 < X.1 ∧ expand (matrix X) (n+1) <+: matrix Y := by
  obtain ⟨k,h⟩ := TrioCofPsi.trioPsi_expand_prefix X hd n
  have hn := (TrioCofPsi.lim_of_dom _ (allNil_of_state X) hd).1
  refine ⟨exbE0.step X k,Term.step_lt X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn (k+1),?_⟩
  rw [mapped,matrix]
  exact h.map _

theorem previous (hd : Term.dom X.1 = Term.t1) :
    ∃ Y : exbE0.State, X.1 = Term.addT Y.1 Term.t1 ∧ Y.1 < X.1 := by
  obtain ⟨β,hb⟩ := TrioSucc.eq_addT_one_of_dom _ hd
  have he : (exbE0.step X 0).1 = β := by
    change Term.fs X.1 _ = β
    rw [hb,TrioSucc.fs_addT_one]
  refine ⟨exbE0.step X 0,by rw [he,hb],by rw [he,hb];exact lt_addT_t1 _⟩

theorem line : Line 0 (matrix X) := by
  induction X using WellFounded.induction (InvImage.wf (fun X : exbE0.State => X.1) Term.OTLt_wf) with
  | h X ih =>
    have h (Y : exbE0.State) (hy : Y.1 < X.1) : Line 0 (matrix Y) := ih Y ⟨Y.2.1,X.2.1,hy⟩
    by_cases hn : X.1 = .nil
    · rw [matrix,hn]
      exact (Trace.initial (k := 0) (i := 0) (by decide)).line
    rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hn with hd|hd
    · obtain ⟨Y,he,hy⟩ := previous X hd
      by_cases hz : Y.1 = .nil
      · rw [matrix,he,hz]
        exact (checkLine_iff (Locate.accepts_iff.mp (by decide))).mp (by decide)
      cases ht : TrioSucc.sZ Y.1 with
      | false => exact join X Y he hz ht (h Y hy)
      | true =>
        have hm : matrix X = matrix Y ++ [(TrioSucc.sX Y.1+1,TrioSucc.sI Y.1,0)] := by
          simp [matrix,he,TrioSucc.omegaIndexMatrix_succ,ht,ofL,List.getD_eq_getElem?_getD]
        have hr := full_read X hn
        have hl := mono X Y hy
        have hu := bound X hn
        rw [hm] at hr hl hu ⊢
        exact March.snoc (h Y hy) hr hl hu
    obtain ⟨Y,hy,hp⟩ := covers X hd 0
    obtain ⟨hl,he⟩ := initial (h Y hy) hp
    exact Line.add_last (nonempty X hn) hl (full_read X hn) (bound X hn) (he.trans_lt (mono X Y hy))

#print axioms line
end Ytosk.Inverse.Index

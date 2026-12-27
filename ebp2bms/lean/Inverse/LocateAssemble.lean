import Inverse.LocatePieces
import Inverse.LocateFamilies

/-! # Inverting arbitrary descending chains of (211) blocks -/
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
open Groups (Small Placed Sound piece pieces arg label pack Bounded)
variable {L R : List (Mat × T)} {S : trio.State} {y : T}

namespace Trace

def Copies (k : Nat) (L : List (Mat × T)) (D : trio.State) :=
  ∀ n, Trace k (Groups.chain k L ++ pieces (List.replicate n (D.1,z)))

theorem copies_of_lt (h : Trace k (Groups.chain k L ++ piece D.1)) (hp : Placed k L)
    (ht : Tree D.1 x) (hx : Small k x) (hr : rank E < rank D) : Copies k L E := by
  obtain ⟨S,hS,hs⟩ := Groups.next_spec E
  have hh : rank S ≤ rank D := hs.trans_le (Order.succ_le_of_lt hr)
  have hu := h.piece_down hp ht hx hh
  have hi : ht.cut.Inside S := (inside_rank _ _).mpr hh
  have ht' := ht.path D rfl hi
  have hy : Small k (evaluate S.1) :=
    ⟨ht'.data.2.2.ot,(ht.cut.upper hi).trans_lt (ht.eval.trans_lt hx.bound)⟩
  intro n
  have hf := hu.piece_children hp ht' hy (by rw [hS];simp) n
  rw [show Groups.chain k L ++ piece S.1 = Groups.chain k L ++ piece E.1 ++ [(3,0,0)] by
    rw [hS];simp [piece,TRIO.shiftr01,List.append_assoc],Groups.repeat_step _ _ z] at hf
  exact hf

theorem Copies.one (h : Copies k L D) : Trace k (Groups.chain k L ++ piece D.1) := by
  simpa [pieces] using h 1

theorem Copies.assemble (h : Copies k L D) (hp : Placed k L) (ht : Tree D.1 x)
    (hx : Small k x) {W : List Mat} (hb : Bounded (W.map label) D) :
    Trace k (Groups.chain k L ++ pieces (W.map label)) ∧ Placed k (L ++ W.map label) := by
  induction W generalizing L D x with
  | nil => exact ⟨h 0,by simpa⟩
  | cons M W ih =>
    rw [List.map_cons] at hb ⊢
    obtain ⟨S,hS,hl⟩ := hb.1 (label M) (by simp)
    change S.1 = M at hS
    subst M
    have hh := List.pairwise_cons.mp hb.2
    have hm : Bounded (W.map label) S := by
      refine ⟨?_,hh.2⟩
      intro p hm
      obtain ⟨E,hE,_⟩ := hb.1 p (List.mem_cons_of_mem _ hm)
      refine ⟨E,hE,le_of_not_gt ?_⟩
      rw [Peel.lex,hE];exact hh.1 p hm
    have hu : Copies k L S := by
      rcases hl.eq_or_lt with he|he
      · rwa [Common.injective he]
      exact h.one.copies_of_lt hp ht hx he
    have h' : Copies k (L ++ [label S.1]) S := by
      intro n
      have hg := hu (n+1)
      rw [List.replicate_succ,Groups.pieces_cons] at hg
      rw [label,Groups.snoc];exact hg
    have hi : ht.cut.Inside S := (inside_rank _ _).mpr hl
    have ht' := ht.path D rfl hi
    have hy : Small k (evaluate S.1) :=
      ⟨ht'.data.2.2.ot,(ht.cut.upper hi).trans_lt (ht.eval.trans_lt hx.bound)⟩
    have hg := ih h' (hp.copies ht' hy 1) ht' hy hm
    rw [List.append_assoc,List.singleton_append] at hg
    rw [label,Groups.snoc] at hg
    rw [label,Groups.pieces_cons]
    exact hg

theorem chain_start (h : Trace k D.1) (ht : Tree D.1 x) (hr : rank E < rank D) :
    Copies k [] E := by
  have hs : Trace k (Groups.chain k [] ++ piece D.1) := by
    simpa [Peel.form,Groups.chunk_eq,Groups.chain,pieces,piece] using h.lift
  exact hs.copies_of_lt (by simp [Placed,Sound]) ht ⟨ht.data.2.2.ot,ht.eval ▸ h.line.bound⟩ hr

theorem pack_trace (h : Trace k D.1) (ht : Tree D.1 x) (hr : rank E < rank D)
    {W : List Mat} (hb : Bounded (W.map label) E) :
    Trace k (pack k W) ∧ Placed k (W.map label) := by
  have hi : ht.cut.Inside E := (inside_rank _ _).mpr hr.le
  have ht' := ht.path D rfl hi
  have hy : Small k (evaluate E.1) :=
    ⟨ht'.data.2.2.ot,(ht.cut.upper hi).trans_lt h.line.bound⟩
  have hg := (h.chain_start ht hr).assemble (by simp [Placed,Sound]) ht' hy hb
  simpa [pack,Groups.chain,pieces] using hg

#print axioms Copies.assemble
#print axioms pack_trace
end Trace

theorem group_bounds (hp : Placed k L) (hs : standard (Groups.chain k L)) :
    Remaining.At (Groups.chain k L) := by
  cases L using List.reverseRecOn with
  | nil =>
    rw [show Groups.chain k [] = Groups.stem k by simp [Groups.chain,pieces]]
    cases k with
    | zero => exact Stack.bounds Fan.segment Fan.contains_high (by decide)
    | succ k => exact Strip.bound (by omega)
  | append_singleton L q =>
    obtain ⟨M,x⟩ := q
    have ht : Tree M x := hp.1 _ (List.mem_append_right _ List.mem_cons_self)
    have hx : Small k x := ⟨ht.data.2.2.ot,hp.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
    have hp' : Placed k L := ⟨fun p h => hp.1 _ (List.mem_append_left _ h),
      fun p h => hp.2 _ (List.mem_append_left _ h)⟩
    rw [Groups.snoc] at hs ⊢
    by_cases hn : M = []
    · subst M;exact Layers.bound hp' hs.1 hs.2
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact Groups.succ_case hp' ht hx hn hz rfl hs.1 hs.2
    exact Groups.limit_case hp' ht hx hn hz rfl hs.1 hs.2

namespace Fan

def Ordered (W : List Mat) :=
  (∀ M ∈ W, standard M ∧ TRIO.seqlex M Fan.summit.1) ∧
    W.Pairwise (fun M N => ¬ TRIO.seqlex M N)

variable {W : List Mat}

theorem assembled (h : Ordered W) (k : Nat) :
    Trace k (pack k W) ∧ Placed k (W.map label) := by
  cases W with
  | nil =>
    rw [show pack k [] = Groups.stem k by simp [pack,Groups.chain,pieces]]
    exact ⟨Trace.initial (Nat.sub_le _ 1),by simp [Placed,Sound]⟩
  | cons M W =>
    have hv := h.1 M List.mem_cons_self
    let D : trio.State := ⟨M,hv.1⟩
    have hp := List.pairwise_cons.mp h.2
    apply (top_trace.mono (Nat.zero_le k)).pack_trace Fan.summit_tree (E := D) (Peel.lex.mpr hv.2)
    refine ⟨?_,by rw [List.pairwise_map];exact h.2⟩
    intro p hq
    obtain ⟨N,hh,rfl⟩ := List.mem_map.mp hq
    refine ⟨⟨N,(h.1 N hh).1⟩,rfl,Criterion.lex_le ?_⟩
    rcases List.mem_cons.mp hh with rfl|hh
    · exact seqlex_irrefl _
    exact hp.1 _ hh

def treeTerm (k : Nat) (W : List Mat) := F k (omega (arg (W.map label)))

theorem assembled_value (h : Ordered W) (k : Nat) :
    evaluate (pack k W) = treeTerm k W :=
  piece_value (assembled h k).2 (assembled h k).1.line.last.std

theorem assembled_bounds (h : Ordered W) (k : Nat) :
    Remaining.At (pack k W) :=
  group_bounds (assembled h k).2 (assembled h k).1.line.last.std

theorem assembled_run (h : Ordered W) (k : Nat) :
    run (writeTerm (treeTerm k W)) (budget (pack k W).length) = some (pack k W) := by
  rw [← assembled_value h];exact (assembled h k).1.run

theorem assembled_nest (h : Ordered W) (hk : k ≤ j) (n : Nat) :
    run (writeTerm (Trace.term j n (treeTerm k W)))
      (budget (n * Markers.width j + (pack k W).length)) = some (Trace.nest j n (pack k W)) := by
  rw [← assembled_value h,← Trace.nest_size]
  exact ((assembled h k).1.mono hk).nest_run n

#print axioms assembled_run
#print axioms assembled_bounds
#print axioms assembled_nest
end Fan
end Ytosk.Inverse.Locate

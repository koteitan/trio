import Inverse.CanopyDiagonal

/-! # Constructing any ordered nonempty list of upgraded pairs -/
namespace Ytosk.Inverse.Canopy
open T Forest Levels Graft
open Groups (liftBy Sound)
open Mountain (upper Cargo repeated)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Grove.Diagonal (Sorted)

variable {A B D : trio.State} {S : Cargo} {M N P : Mat} {x y : T}

def Capacity (P : Mat) (A : trio.State) :=
  ∀ n, standard (P ++ entries 1 0 (repeated A.1 z n))

theorem lower (hs : standard (P ++ piece 1 0 B.1)) (hl : rank A ≤ rank B) :
    standard (P ++ piece 1 0 A.1) := by
  rw [piece_eq,← List.append_assoc] at hs ⊢
  exact Woods.down 2 (by decide) _ hs hl

theorem capacity (hs : standard (P ++ piece 1 0 B.1)) (hl : rank A < rank B)
    (ht : Tree A.1 x) : Capacity P A := by
  obtain ⟨E,he,hr⟩ := Groups.next_spec A
  have hu := lower (A:=E) hs (hr.symm ▸ Order.succ_le_of_lt hl)
  have hx : P ++ piece 1 0 E.1 = P ++ piece 1 0 A.1 ++ [(2,0,0)] := by
    rw [he];simp [piece,inside,Groups.lift_shift,TRIO.shiftr01]
  rw [hx] at hu
  intro n
  have hh : standard (expand (P ++ piece 1 0 A.1 ++ [(2,0,0)]) n) :=
    ⟨.exp _ hu.1,expand_ne_SRO hu.1 _⟩
  rw [piece,Mountain.repeat_tag (r:=0) P (inside_floor ht 1 0)] at hh
  rw [entries_repeat];exact hh

theorem initial (hl : rank D < rank roof) (ht : Tree D.1 x) :
    Capacity [(0,0,0)] D := by
  rw [BMRank.eqn roof (by decide),Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  have hj : rank D < rank (trio.step roof (i+1)) := (Order.lt_succ_iff.mp hi).trans_lt
    (Groups.strict_steps (N:=roof) (by decide) (by decide) i)
  have hu : standard (stem ++ liftBy 2 (trio.step roof (i+1)).1) := by
    have he : (trio.step roof (i+2)).1 = stem ++ liftBy 2 (trio.step roof (i+1)).1 :=
      Pier.cap_step (A:=stem) (d:=2) parent roof.2 _
    rw [← he]; exact (trio.step roof _).2
  exact capacity (P:=[(0,0,0)]) hu hj ht

theorem Capacity.assemble (h : Capacity P A) (hb : Groups.Bounded S A) (hs : Sound S) :
    standard (P ++ entries 1 0 S) := by
  induction S generalizing P A with
  | nil => exact h 0
  | cons p S ih =>
    obtain ⟨M,x⟩ := p
    obtain ⟨B,hB,hl⟩ := hb.1 (M,x) List.mem_cons_self
    change B.1 = M at hB
    subst M
    have hh := List.pairwise_cons.mp hb.2
    have hm : Groups.Bounded S B := by
      refine ⟨?_,hh.2⟩
      intro p hp
      obtain ⟨D,hD,_⟩ := hb.1 p (List.mem_cons_of_mem _ hp)
      refine ⟨D,hD,le_of_not_gt ?_⟩
      rw [Peel.lex,hD];exact hh.1 p hp
    have hx : Capacity P B := by
      rcases hl.eq_or_lt with e|e
      · rwa [Common.injective e]
      apply capacity (B:=A) (x:=x) _ e (hs _ List.mem_cons_self)
      simpa [entries,repeated] using h 1
    rw [entries_cons,← List.append_assoc]
    apply ih _ hm (fun p hp => hs _ (List.mem_cons_of_mem _ hp))
    intro n
    have hh' := hx (n+1)
    rw [repeated,List.replicate_succ,entries_cons,← List.append_assoc] at hh'
    exact hh'

theorem standard_trunk (hs : Sound S) (hl : Below S) (h : Sorted S) : standard (trunk S) := by
  cases S with
  | nil => exact Interval.standard (.diag 0)
  | cons p S =>
    have ht := hs p List.mem_cons_self
    let A : trio.State := ⟨p.1,ht.data.1,ht.data.2.1⟩
    have hh := below_roof (D:=A) ht (hl p List.mem_cons_self)
    have ho := Grove.Diagonal.order hs h
    apply (initial hh ht).assemble _ hs
    refine ⟨?_,ho⟩
    intro q hq
    have hu := hs q hq
    refine ⟨⟨_,hu.data.1,hu.data.2.1⟩,rfl,le_of_not_gt ?_⟩
    rw [Peel.lex]
    rcases List.mem_cons.mp hq with rfl|hq
    · exact seqlex_irrefl _
    exact (List.pairwise_cons.mp ho).1 q hq

theorem assembled (hp : Positive S) (hl : Below S) (hd : Sorted S) (hn : S ≠ []) :
    standard (trunk S) ∧ Val (trunk S) (target S) := by
  have hs := standard_trunk (fun p h => (hp p h).1) hl hd
  refine ⟨hs,?_⟩
  rw [← (good hp hl hd).val hn hs]
  exact evaluate_val hs.1 hs.2

#print axioms assembled
end Ytosk.Inverse.Canopy

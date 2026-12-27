import Inverse.LocateSteps

/-! # The two closure tests for the partial inverse -/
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

/-- Both sets of one-step successors have successful inverses. -/
structure Closed (a : exbOT.State) (D : trio.State) : Prop where
  input : ∀ b, exbOT.Rel b a → ∃ E, Hit b E
  output : ∀ E, trio.Rel E D → ∃ b, Hit b E

theorem Closed.cofinal (h : Closed a D) (hd : Hit a D) (hr : trio.Rel E D) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen trio.Rel E C := by
  obtain ⟨b,hb⟩ := h.output E hr
  have ht := (source_reach _ _).mp ((hb.reach hd).mp (.single hr))
  have hn : a.1 ≠ .nil := by intro e;rw [e] at ht;exact not_lt_z _ ht
  obtain ⟨n,hu⟩ := Term.exbOT_exists_le_step a hn b.2.1 ((read_lt _ _).mp ht)
  have hh : exbOT.Rel (exbOT.step a n) a := ⟨hn,n,rfl⟩
  obtain ⟨C,hc⟩ := h.input _ hh
  refine ⟨_,hh,_,hc,?_⟩
  rcases Term.le_iff_lt_or_eq.mp hu with hl|he
  · exact ((hb.reach hc).mpr ((source_reach _ _).mpr ((read_lt _ _).mpr hl))).to_reflTransGen
  have he' : b = exbOT.step a n := Subtype.ext he
  rw [he'] at hb;rw [hb.unique hc]

theorem Closed.raw_cofinal (h : Closed a D) (hd : Hit a D) {M : (bmsAllL 2).State}
    (hr : (bmsAllL 2).Rel M (embed D)) :
    ∃ b : exbOT.State, exbOT.Rel b a ∧ ∃ C, Hit b C ∧ ReflTransGen (bmsAllL 2).Rel M (embed C) := by
  obtain ⟨hn,n,rfl⟩ := hr
  have he : embed (trio.step D (n+1)) = (bmsAllL 2).step (embed D) n := expand_bridge D.2.1 n
  obtain ⟨b,hb,C,hc,hr⟩ := h.cofinal hd (reflect_step ⟨hn,n,he⟩)
  rw [← he]
  exact ⟨b,hb,C,hc,embed_reach hr⟩

theorem Closed.raw_step (h : Closed a D) (hd : Hit a D) (hr : exbOT.Rel b a) :
    ∃ E, Hit b E ∧ TransGen (bmsAllL 2).Rel (embed E) (embed D) := by
  obtain ⟨E,he⟩ := h.input _ hr
  exact ⟨E,he,he.step hd hr⟩

theorem closed_iff : Complete ↔ ∀ a D, Hit a D → Closed a D := by
  rw [complete_iff]
  refine ⟨fun ⟨ho,ht⟩ _ _ _ => ⟨fun b _ => ht b,fun E _ => ho E⟩,?_⟩
  intro h
  constructor
  · intro D
    obtain ⟨k,hk⟩ := Snoc.under D.2.1 D.2.2
    have hh : ReflTransGen trio.Rel D (A k) := hk.trans (by
      obtain ⟨L,he⟩ := expansion_prefix SRO (Nat.le_succ k)
      have hl : rank (Snoc.first k) ≤ rank (A k) := Mountain.prefix_le (L := L) he
      rcases hl.eq_or_lt with h'|h'
      · rw [Common.injective h']
      exact (BMRank.rank_lt_iff.mp h').to_reflTransGen)
    suffices ∀ B C, ReflTransGen trio.Rel B C → (∃ a, Hit a C) → ∃ b, Hit b B from
      this D _ hh ⟨_,marker k⟩
    intro B C hr
    induction hr with
    | refl => exact id
    | tail _ hr ih => rintro ⟨a,ha⟩;exact ih ((h _ _ ha).output _ hr)
  intro a
  obtain ⟨k,hk⟩ := Common.above_term a
  have hh := (source_reach _ _).mpr ((read_lt _ _).mpr (Term.lt_of_val_lt_OT a.2.1 (Common.marker k).2.1 hk))
  suffices ∀ b c, TransGen exbOT.Rel b c → (∃ D, Hit c D) → ∃ E, Hit b E from
    this a _ hh ⟨_,marker k⟩
  intro b c hr
  induction hr with
  | single hr => rintro ⟨D,hD⟩;exact (h _ _ hD).input _ hr
  | tail _ hr ih => rintro ⟨D,hD⟩;exact ih ((h _ _ hD).input _ hr)

theorem Fan.closed (hx : isOT x = true) (hl : x < Fan.ceiling) (hc : cof x = .omega)
    (he : readTerm a.1 = F k (omega x)) (hh : Hit a D) : Closed a D := by
  refine ⟨?_,fun _ hr => Fan.output_step hx hl hc he hh hr⟩
  rintro _ ⟨_,n,rfl⟩
  exact Fan.step_hit hx hl hc he n

#print axioms Closed.raw_cofinal
#print axioms Closed.raw_step
#print axioms closed_iff
#print axioms Fan.closed
end Ytosk.Inverse.Locate

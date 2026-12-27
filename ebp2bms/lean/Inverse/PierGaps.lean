import Inverse.PierCut
/-! # Common intervals above (000)(111)(210) and all the higher prefixes -/
namespace Ytosk.Inverse.Gaps
open T Forest Groups Markers
open Witness (highM)
open Principal (standard)
variable {P Q : Mat} {D : trio.State} {c : Nat × Nat × Nat}

def Higher (P : Mat) := 2 < P.length ∧ col P 2 = (2,1,1)

theorem High.after_beacon (h : High P) (hp : Higher P) :
    TRIO.seqlex Beacon.summit.1 P := by
  have hs : standard P := ⟨h.base.seed.tree.data.1,h.base.seed.tree.data.2.1⟩
  have hh : col P 0 = (0,0,0) := Principal.head ⟨_,hs⟩
  have hf := h.front
  obtain ⟨hn,hc⟩ := hp
  rw [Beacon.summit_eq]
  rcases P with _|⟨a,_|⟨b,_|⟨c,Q⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hn <;> try omega
  change a = _ at hh
  change b = _ at hf
  change c = _ at hc
  subst a b c
  simp [TRIO.seqlex,TRIO.collt]

theorem High.start (h : High P) (hp : Higher P) : Pier.Start P (Snoc.arg P) := by
  have hs : standard P := ⟨h.base.seed.tree.data.1,h.base.seed.tree.data.2.1⟩
  have hv := (Woods.tree_lt (E := ⟨P,hs⟩) Beacon.summit_tree h.base.seed.tree).mp
    (Peel.lex.mpr (h.after_beacon hp))
  refine ⟨⟨h.base.seed,rfl⟩,?_,h.big _⟩
  exact ((psi_lt_psi_z_iff.mp hv).resolve_left (lt_irrefl _)).2.le

theorem High.pier (h : High P) (hp : Higher P) :
    Low.Range P (Pier.limit P) :=
  Pier.full_range (h.start hp) (Badge.middle (Badge.upper
    (Badge.lift_three h.base.seed.atomic h.size h.front h.ext hp.1 hp.2)))

def Past (c : Nat × Nat × Nat) (Q : Mat) :=
  (c = (3,1,0) ∧ Q ≠ []) ∨ c = (3,2,0) ∨ c = (3,2,1)

theorem past (hs : Unresolved P c Q) (hd : D.1 = Badge.base P ++ c::Q)
    (hl : TRIO.seqlex (Pier.limit P) D.1) : Past c Q := by
  rw [hd,Pier.limit,Badge.ext,TRIO.seqlex_append_cancel] at hl
  rcases hs with ⟨rfl,_⟩|⟨_,hs⟩
  · simp [TRIO.seqlex,TRIO.collt] at hl
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · simp [TRIO.seqlex,TRIO.collt] at hl
  · simp [TRIO.seqlex,TRIO.collt] at hl
  · exact .inl ⟨rfl,fun he => by rw [he] at hl;exact seqlex_irrefl _ hl⟩
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem complete_above_pier
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Higher P →
      ∀ c Q, D.1 = Badge.base P ++ c::Q → Past c Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) → Higher (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1)
    (first : ∀ D : trio.State, Earlier D → Limit.Core D → TRIO.seqlex PierCut.summit.1 D.1 →
      TRIO.seqlex D.1 [(0,0,0),(1,1,1),(2,1,1)] → ∀ Q, D.1 = Beacon.summit.1 ++ Q →
      Snoc.Ready D.1) : Complete := by
  apply complete_above_parade
  · intro D ih hc P h hp c Q hd hu
    by_cases hl : TRIO.seqlex (Pier.limit P) D.1
    · exact low D ih hc P h hp c Q hd (past hu hd hl)
    apply h.pier hp D hc _ hl
    rw [hd,Badge.base,List.append_assoc];exact TRIO.seqlex_prefix (by simp) _
  intro D ih hc k W h hg hs
  obtain ⟨a,Q,hd,hq⟩ := hs
  rcases pack_prefix k W with he|hp
  · rw [he] at hq hd
    by_cases hl : TRIO.seqlex PierCut.summit.1 D.1
    · have hu := hg.1.upper
      rw [he] at hu
      apply first D ih hc hl hu Q
      have hx := TRIO.seqlex_trans (show TRIO.seqlex Beacon.summit.1 PierCut.summit.1 by
        rw [PierCut.summit_eq];exact TRIO.seqlex_prefix (by decide) _) hl
      rcases hq with ⟨_,hn⟩|⟨rfl,_⟩|rfl
      · contradiction
      · rw [hd,Beacon.summit_eq] at hx
        change TRIO.seqlex (highM.1 ++ [(2,1,0)]) _ at hx
        rw [TRIO.seqlex_append_cancel] at hx
        simp [TRIO.seqlex,TRIO.collt] at hx
      rw [hd];rfl
    exact PierCut.full_range D hc (he ▸ hg.1.lower) hl
  exact high D ih hc k W h hp hg ⟨a,Q,hd,hq.imp And.left (fun hh => hh.imp And.left id)⟩

#print axioms complete_above_pier
end Ytosk.Inverse.Gaps

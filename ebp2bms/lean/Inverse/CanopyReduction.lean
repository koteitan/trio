import Inverse.CanopyOrder

/-! # It suffices to certify matrices ending in bare pairs -/
namespace Ytosk.Inverse.Canopy
open T Forest
open Stack (Tree)
open BMRank (rank)
open Mountain (Cargo)
variable {A B D : trio.State} {x : T} {S : Cargo}

/-- The prefixes through Arch.summit are already certified.
    For a longer prefix it suffices to handle a final string of bare pairs. -/
def Tails : Prop := ∀ (D : trio.State) (S : Cargo) (n : Nat), Good S →
  D.1 = branch S n → rank Arch.summit < rank D → rank D < rank roof → Certified D.1

theorem induct (h : Tails) : Scheme.Induct Shape roof := by
  intro D hd
  induction D using WellFounded.induction bm4_wf.transGen with
  | h D rec =>
    intro t ht _
    by_cases hs : rank D ≤ rank Arch.summit
    · have hv := Arch.summit_tree.path Arch.summit rfl
        ((Locate.inside_rank Arch.segment D).mpr hs)
      rw [(ht.roots D.2).value D.2.1 D.2.2] at hv
      exact hv
    have ih : Scheme.Induct Shape D :=
      fun E he => rec E (BMRank.rank_lt_iff.mp he) (he.trans hd)
    generalize he : D.1 = M at ht
    cases ht with
    | @full S hg hn =>
      induction S using List.reverseRecOn with
      | nil => contradiction
      | append_singleton S p _ =>
        obtain ⟨M,x⟩ := p
        rw [← he];exact solve hg he ih
    | tail hg n =>
      have hv := h D _ n hg he (lt_of_not_ge hs) hd
      unfold Certified at hv
      rw [he] at hv
      rw [(hg.branch_roots n (he ▸ D.2)).value (he ▸ D.2.1) (he ▸ D.2.2)] at hv
      exact hv

theorem roof_iff : Tree roof.1 ceiling ↔ Tails := by
  refine ⟨fun ht D _ _ _ _ _ hd => ?_,fun h => roof_solve (induct h)⟩
  exact ht.path roof rfl (BMRank.rank_lt_iff.mp hd).to_reflTransGen

theorem earlier_iff : Earlier roof ↔ Tails := by
  rw [← roof_iff]
  exact ⟨roof_at,fun ht D hh => ht.path roof rfl hh.to_reflTransGen⟩

theorem rank_iff : Tails ↔ ∀ D : trio.State, rank D ≤ rank roof → BMRank.Correct D := by
  refine ⟨fun h D hd => ?_,fun h => earlier_iff.mp ?_⟩
  · have ht := roof_iff.mpr h
    exact BMRank.of_tree (ht.path roof rfl ((Locate.inside_rank ht.cut D).mpr hd))
  suffices ∀ D : trio.State, rank D ≤ rank roof → Certified D.1 from
    fun D hh => this D (BMRank.lt hh).le
  intro D hd
  induction D using WellFounded.induction bm4_wf.transGen with
  | h D rec =>
    have ih : Earlier D := fun E he => rec E he ((BMRank.lt he).le.trans hd)
    apply Forest.induction_step ih
    intro ha _
    apply BMRank.certified_of_rank ih ha
    · rw [← Weak.atomic_root ha D.2.1 D.2.2]; exact (h D hd).1
    rw [← BMRank.principal,← Weak.atomic_root ha D.2.1 D.2.2]
    exact (h D hd).2

#print axioms roof_iff
#print axioms rank_iff
end Ytosk.Inverse.Canopy

import Inverse.VaultRegularNext

/-! # Only the uncounted intervening column remains -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local


namespace LocalOrder
open OrderProof (Adj Below)
variable (good : Terms)

open V3Main ThirdRow

def LastCase := ∀ {M r L q}, ThirdRow.Case M r L → Good3 M (valuation M) →
    Twins M (valuation M) → par M 0 (r+L) = some q → q ≠ r → ¬ Counted M r q →
    ∀ k, AtCentre M r (k+2)

include good
theorem higherCopies (hc : ∀ {r L}, ThirdRow.Case M r L → ∀ k, AtCentre M r (k+2)) (hs : standard M)
    (hg : Good3 M (valuation M)) (hz : col M (M.length-1) ≠ (0,0,0)) (k : Nat) :
    Good3 (expand M (k+2)) (valuation (expand M (k+2))) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨r,hr⟩ := parLast_of X.e00 X.r01 X.r12 hz
  have hl := par_lt _ _ _ _ hr
  let L := M.length-1-r
  have hp : 0 < L := by unfold L;omega
  have ht' : r+L+1 = M.length := by unfold L;omega
  have he : M.length-1 = r+L := by omega
  rw [he] at hr
  have ho (n) : Outputs (expand M n) :=
    (good _ ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩).ot_o
  have ht := (good _ (Sibling.take (i:=r+L) hs)).ot_o
  by_cases hz' : entry M 2 (r+L) = 0
  · by_cases hy : entry M 1 (r+L) = 0
    · have hrow : TRIO.srow M (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,hz',hy];rfl
      rw [hrow] at hr
      have h : Horizontal.Case M r L := ⟨hs,ht',hp,hr,hy,hg⟩
      exact (earlierStep good hs (Nat.le_succ (k+2)) (flat h ht k (ho _))).1
    have hrow : TRIO.srow M (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,hz'];split_ifs <;> omega
    rw [hrow] at hr
    have hx := anc0_e0_lt (anc0_of_par M 1 _ _ hr) (by omega)
    have h : Pivot.Case M r L (entry M 0 (r+L) - entry M 0 r) :=
      ⟨hs,ht',hp,by omega,hr,hz'⟩
    exact pivot h hg ht (fun _ => ho _) k
  have hrow : TRIO.srow M (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr
  have h : ThirdRow.Case M r L := ⟨hs,ht',hp,hr⟩
  exact third good h hg (hc h) k



theorem simultaneous (hc : LastCase) :
    ∀ M, standard M → Good3 M (valuation M) ∧ Twins M (valuation M) := by
  rintro M ⟨hs,hne⟩
  induction hs with
  | sro => contradiction
  | @exp M n hs ih =>
    by_cases h : M = SRO
    · subst M;exact ⟨base n,OrderProof.base n⟩
    obtain ⟨hg,ht⟩ := ih h
    have hm : standard M := ⟨hs,h⟩
    have take (k) := And.intro (shorter good hm hg k).1 (shorten good hm hg ht k)
    by_cases he : M = []
    · subst M;exact ⟨hg,ht⟩
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [expand_zero_last he hz];exact take _
    have ha {r L} (h : ThirdRow.Case M r L) : ∀ k, AtCentre M r (k+2) := by
      obtain ⟨q,hq⟩ := h.prev
      by_cases hne : q = r
      · subst q;exact direct h hq good hg
      by_cases hq' : Counted M r q
      · exact counted good h hg ht hq hne hq'
      exact hc h hg ht hq hne hq'
    have gg : ∀ m, Good3 (expand M m) (valuation (expand M m)) := by
      intro m
      match m with
      | 0 =>
        obtain ⟨p,_,hp⟩ := expand_zero_take he
        rw [hp];exact (take _).1
      | 1 => rw [expand_one];exact (take _).1
      | k+2 => exact higherCopies good ha hm hg hz k
    refine ⟨gg n,?_⟩
    clear hne
    induction n with
    | zero =>
      obtain ⟨p,_,hp⟩ := expand_zero_take he
      rw [hp];exact (take _).2
    | succ n ih =>
      cases n with
      | zero => rw [expand_one];exact (take _).2
      | succ n => exact next good hm hg ht hz (by omega) ha gg ih

omit good in
theorem criterion : OrderProof.Regular ↔ (∀ M, standard M → Outputs M) ∧ LastCase := by
  refine ⟨fun hg => ⟨fun _ hs => (hg _ hs).ot_o,?_⟩,fun ⟨ho,hc⟩ M hs =>
    (simultaneous (terms ho) hc M hs).1⟩
  intro M r L q h hm _ _ _ _
  exact centres hg h hm

omit good in
theorem complete (ho : ∀ M, standard M → Outputs M) (hc : LastCase) : Complete :=
  OrderProof.complete_of_regular (criterion.mpr ⟨ho,hc⟩)

#print axioms criterion
#print axioms complete
end LocalOrder

end Ytosk.Inverse.Regularity


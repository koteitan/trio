import Inverse.VaultRegularCentre

/-! # A two-part criterion for the full inverse -/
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
variable (h : Pivot.Case M r L d)

open V3Main OrderProof

theorem expand_regular (good : Terms) (hc : Centres) (hs : standard M)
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
  exact third good h hg (hc h hg) k


theorem base (n : Nat) : Good3 (expand SRO n) (valuation (expand SRO n)) := by
  obtain ⟨ρ,rk,I,_⟩ := hBaseR n
  have hs : standard (expand SRO n) := ⟨.exp _ .sro,expand_ne_SRO .sro _⟩
  have J := WfExQ1.Inv3V2.toV3 I
  have ha := agree_of_cons J.cons (consistent hs.1 hs.2) J.rank
  exact good3_congr J.good ha

theorem regular (good : Terms) (hc : Centres) : Regular := by
  rintro M ⟨hs,hne⟩
  induction hs with
  | sro => contradiction
  | @exp M n hs ih =>
    by_cases h : M = SRO
    · subst M;exact base n
    have ht := ih h
    have hm : standard M := ⟨hs,h⟩
    by_cases he : M = []
    · subst M;exact ht
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [expand_zero_last he hz];exact (shorter good hm ht _).1
    match n with
    | 0 =>
      obtain ⟨p,_,hp⟩ := expand_zero_take he
      rw [hp];exact (shorter good hm ht _).1
    | 1 => rw [expand_one];exact (shorter good hm ht _).1
    | k+2 => exact expand_regular good hc hm ht hz k

theorem regular_iff : Regular ↔ (∀ M, standard M → Outputs M) ∧ Centres :=
  ⟨fun hg => ⟨fun _ hs => (hg _ hs).ot_o,centres hg⟩, fun h => regular (terms h.1) h.2⟩

theorem complete (ho : ∀ M, standard M → Outputs M) (hc : Centres) : Complete :=
  complete_of_regular (regular_iff.mpr ⟨ho,hc⟩)

#print axioms regular_iff
#print axioms complete

end Ytosk.Inverse.Regularity


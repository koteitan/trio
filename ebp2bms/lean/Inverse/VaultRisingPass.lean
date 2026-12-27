import Inverse.VaultRisingErase

/-! # Pass a bracket through ordinary and absorbing parents -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Rising
open Ladder (base offset suffix)
open Horizontal.Short (Band Between)

def Full (v b a : T) := psi a (total v b) z
def Live (v b c a : T) (n : Nat) := psi a (stage v b c n) z

structure Holds (v b c : T) (n : Nat) (a t y : T) : Prop where
  band : Band t y (level v n)
  wrapped : t ≠ Full v b a → Wrapped a t y (level v n)
  same : t = Full v b a → y = Live v b c a n

def first (v b a x t : T) :=
  decide (a = v) && decide (t = Full v b v) && isOT x &&
    decide (∀ q ∈ summands x, Om (index v) ≤ q) && decide (spArg a z x = b)

def pass (v b a x t s u : T) :=
  isOT t && isOT u && decide (cof u = Cof.omega) &&
  if t = Full v b a then
    decide (u = Full v b s) && isOT x && decide (a ≤ s) && decide (s ≤ v) &&
    decide (∀ q ∈ summands x, Full v b s ≤ q) && decide (spArg a z x ≤ b)
  else Horizontal.Short.passive a x u t || expose a x u t ||
    (decide (u ≠ Full v b s) && erase a x s u t)

theorem first_of (h : Data v b c) (he : first v b a x t = true) (n : Nat) :
    input v b c n < Om (index v) ∧ Holds v b c n a t (sf (psi a (sf (add x (input v b c n))) z)) := by
  simp only [first,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨rfl,rfl⟩,ho⟩,hm⟩,he⟩ := he
  rw [h.seed ho hm he n]
  refine ⟨?_,h.band h.ot le_rfl n,fun hn => (hn rfl).elim,fun _ => rfl⟩
  obtain ⟨y,hy⟩ := Data.form (v:=a) (b:=b) (c:=c) n
  rw [hy]
  exact h.low 1 _

theorem pass_of (h : Data v b c) (he : pass v b a x t s u = true) (hp : Holds v b c n s u y)
    (hy : ∃ d m, y = psi d m z) :
    y < u ∧ Holds v b c n a t (sf (psi a (sf (add x y)) z)) := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨ht,hu⟩,hc⟩,he⟩ := he
  refine ⟨hp.band.high.1.trans (Normal.omega_ot hu hc _).2,?_⟩
  split at he
  · rename_i hh
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨hg,hx⟩,ha⟩,hs⟩,hm⟩,he⟩ := he
    rw [hh] at ht ⊢
    rw [hg] at hu
    rw [hp.same hg,Live,h.lift (isOT_sub ht) (isOT_sub hu) ha hs hx hm he]
    exact ⟨h.band (isOT_sub ht) (ha.trans hs) n,fun hn => (hn rfl).elim,fun _ => rfl⟩
  next hn =>
    have hw : Wrapped a t (sf (psi a (sf (add x y)) z)) (level v n) := by
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
      rcases he with (he|he)|⟨hu',he⟩
      · exact plain he ht hp.band hy
      · exact expose_ok he ht (by unfold level;omega) hp.band hy
      exact erase_ok he ht (by unfold level;omega) (hp.wrapped hu')
    exact ⟨hw.band ht,fun _ => hw,fun hh => (hn hh).elim⟩

#print axioms first_of
#print axioms pass_of
end Rising
end Ytosk.Inverse.ThirdRow

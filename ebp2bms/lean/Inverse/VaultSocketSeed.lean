import Inverse.VaultSocketPartial

/-! # Seeded diagonal sequences. The initial copy need not equal the first term of the canonical sequence. -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

open Incline.Projection (Diag)
variable (h : Diag P E d) (ha : Atomic P)

variable {a b u s : T}

structure Seed (P : Mat) (E : trio.State) (b s : T) : Prop where
  end_eq : evaluate E.1 = psi z b z
  start : evaluate P = s
  valid : isOT (psi z b z) = true
  big : cof b = .big z
  ok : SeedOK z b z s

namespace Seed
variable (g : Seed P E b s)

theorem make (he : evaluate E.1 = psi z b z) (hp : evaluate P = psi z u z)
    (ho : isOT (psi z b z) = true) (hc : cof b = .big z)
    (hu : isOT (psi z u z) = true) (hlt : u < b) : Seed P E b (psi z u z) :=
  ⟨he,hp,ho,hc,Deep.Front.seed ho hc hu hlt⟩

include g
theorem next (i : Nat) :
    isOT (gamS z b s i) = true ∧ gamS z b s i < Om one ∧ s ≤ gamS z b s i ∧
    isOT (psi z (fs b (gamS z b s i)) z) = true := by
  refine ⟨gamS_ot g.valid g.big (lt_irrefl' _) g.ok i,
    gamS_lt_om g.valid g.big (lt_irrefl' _) g.ok i,?_,
    isOT_diag_seed g.valid g.big (lt_irrefl' _) g.ok i⟩
  exact (strictMono_nat_of_lt_succ (gamS_mono g.valid g.big (lt_irrefl' _) g.ok)).monotone
    (Nat.zero_le i)

theorem bounds (i : Nat) :
    fs (evaluate E.1) (natT i) ≤ gamS z b s (i+1) ∧ gamS z b s (i+1) < evaluate E.1 := by
  have hn : b ≠ z := by intro hb;have := g.big;rw [hb] at this;contradiction
  rw [g.end_eq,gamS,fs_psi_diag hn g.big (lt_irrefl' _)]
  exact ⟨psi_arg_le (fs_le_of_le g.big (Interval.gam_lower g.big s le_rfl)),
    (lhd_diag_seed g.valid g.big (lt_irrefl' _) g.ok i).1⟩

include h ha
variable (hf : ∀ x, isOT x = true → x < Om one → s ≤ x →
    isOT (psi z (fs b x) z) = true → applyAt P (d+1) x = psi z (fs b x) z)
include hf

theorem series (i : Nat) : evaluate (expand E.1 (i+1)) = gamS z b s i := by
  induction i with
  | zero => rw [show expand E.1 1 = P from first h];exact g.start
  | succ i ih =>
    obtain ⟨hx,hl,hs,hot⟩ := g.next i
    rw [recurrence h ha i,ih,hf _ hx hl hs hot,gamS]

theorem covers : Remaining.At E.1 := by
  refine ⟨by rw [g.end_eq];exact g.valid,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [series h ha g hf]
  exact g.bounds n
end Seed

#print axioms Seed.series
#print axioms Seed.covers
end Ytosk.Inverse.Socket


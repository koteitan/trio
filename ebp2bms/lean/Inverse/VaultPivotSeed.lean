import Inverse.VaultPivotRead

/-! # Locating the diagonal point in a term and checking a common seed -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

def locate (μ b : T) : T → Bool
  | z => false
  | psi a t z =>
    (decide (t = b) && !(lt μ a)) ||
    (decide (t ≠ z) && !(isSucc t) && locate μ b t) ||
    (decide (t = z) && decide (a ≠ z) && !(isSucc a) && locate μ b a)
  | psi _ _ (psi a t c) => locate μ b (psi a t c)

theorem point (hc : cof b = .big μ) (h : locate μ b t = true) :
    ∃ a, ¬ lt μ a = true ∧ DiagAt a b μ t := by
  induction t with
  | z => contradiction
  | psi a v c ia iv ic =>
    cases c with
    | psi _ _ _ =>
      obtain ⟨a,ha,ht⟩ := ic h
      exact ⟨a,ha,.rest ht⟩
    | z =>
      rw [locate] at h
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
      rcases h with ((⟨rfl,ha⟩|⟨⟨hv,hs⟩,h⟩)|⟨⟨⟨rfl,ha⟩,hs⟩,h⟩)
      · have hn : v ≠ z := by rintro rfl;contradiction
        exact ⟨a,Bool.eq_false_iff.mp ha,.here hn hc (Bool.eq_false_iff.mp ha)⟩
      · obtain ⟨q,hq,hd⟩ := iv h
        exact ⟨q,hq,.arg hv hs hd⟩
      obtain ⟨q,hq,hd⟩ := ia h
      exact ⟨q,hq,.sub ha hs hd⟩

def held (μ b t : T) := decide (cof t = Cof.big μ) || locate μ b t

theorem hole (hc : cof b = .big μ) (h : held μ b t = true) :
    HoleT μ b μ t := by
  rw [held,Bool.or_eq_true,decide_eq_true_eq] at h
  exact h.imp_right (point hc)

structure Start (μ b s : T) : Prop where
  ot : isOT (psi μ b z) = true
  big : cof b = .big μ
  pos : z < s
  form : ∃ a v, s = psi a v z
  ok : ∀ a, ¬ lt μ a = true → isOT (psi a b z) = true → SeedOK a b μ s

def ready (μ b u : T) :=
  isOT (psi μ b z) && decide (cof b = Cof.big μ) && isOT (psi μ u z) && lt u b &&
    (comps z (psi μ u z)).all (fun g => lt g (fs b (psi μ u z)))

theorem start (h : ready μ b u = true) : Start μ b (psi μ u z) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ho,hc⟩,hs⟩,hl⟩,hg⟩ := h
  refine ⟨ho,hc,z_lt_psi _ _ _,⟨_,_,rfl⟩,fun a ha hot =>
    seedOK_of_lt_c2 hot hc ha hs hl (fun q _ v hv => .inl (hg v (comps_mono (z_le _) hv)))⟩

namespace Start
variable (g : Start μ b s)
include g

theorem growing (n : Nat) : s ≤ gamS μ b s n :=
  (strictMono_nat_of_lt_succ
    (gamS_mono g.ot g.big (lt_irrefl' _) (g.ok μ (lt_irrefl' _) g.ot))).monotone (Nat.zero_le n)

theorem valid (h : HoleT μ b μ t) (ho : isOT t = true) (n : Nat) :
    isOT (fsD t (gamS μ b s n)) = true ∧ fsD t (gamS μ b s n) < t :=
  hok_of_holeT g.ot g.big (lt_irrefl' _) g.ok ho h n

theorem bounds (ht : locate μ b t = true) (ho : isOT t = true) (n : Nat) :
    fs t (natT n) ≤ fsD t (gamS μ b s n) ∧ fsD t (gamS μ b s n) < t := by
  obtain ⟨a,ha,hd⟩ := point g.big ht
  exact ⟨hd.fs_le_fsD (Interval.gam_lower g.big s le_rfl),
    (g.valid (.inr ⟨a,ha,hd⟩) ho n).2⟩
end Start

#print axioms start
#print axioms Start.bounds
end Trace
end Ytosk.Inverse.Pivot


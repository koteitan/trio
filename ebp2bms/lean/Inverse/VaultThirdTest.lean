import Inverse.VaultThirdLoop

/-! # The last child of the root supplies a growing finite subscript -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Direct
variable {K : List Nat}

structure Base (M : Mat) (L : Nat) : Prop extends Root M L where
  good : Good (expand M 2)
  v₀ : (valuation (expand M 2)).v 0 = z
  v₁ : (valuation (expand M 2)).v (0+L) = one
  bound : ∀ q ∈ nzs (old M L), Lift.W ≤ q
  ot : isOT (raw M L) = true
  high : ∀ q ∈ summands (raw M L), Lift.W ≤ q

def check (M : Mat) (L : Nat) :=
  let N := expand M 2
  decide (0+L+1 = M.length) && decide (0 < L) && decide (par M 2 (0+L) = some 0) &&
    decide (0+L ∈ children (lower M) 0) && decide ((valuation (lower M)).v 0 = z) &&
    Horizontal.good N (valuation N) &&
    decide ((valuation N).v 0 = z) && decide ((valuation N).v (0+L) = one) &&
    decide (∀ q ∈ nzs (old M L), Lift.W ≤ q) && isOT (raw M L) &&
    decide (∀ q ∈ summands (raw M L), Lift.W ≤ q)

theorem base_of (hs : standard M) (h : check M L = true) : Base M L := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,hc⟩,hz⟩,hg⟩,h₀⟩,h₁⟩,hb⟩,ho⟩,hh⟩ := h
  exact ⟨⟨⟨hs,hl,hp,hr⟩,hc,hz⟩,Horizontal.good_of hg,h₀,h₁,hb,ho,hh⟩

end Direct

namespace High
open Direct (Base raw)
open Incline (Large stage ceiling sequence)
open Normal (omega_psi)

def arg (M : Mat) (L : Nat) := spArg z z (raw M L)

def accepts (M : Mat) (L : Nat) :=
  let b := arg M L
  Direct.check M L &&
    isOT b && decide (Lift.W ≤ b) && decide (∀ q ∈ summands b, Lift.W ≤ q) &&
    isOT (psi z b z) && decide (sh z one b = b) &&
    decide ((valuation (expand M 2)).o (0+L) = input b 0) &&
    decide (evaluate M = ceiling b)

def found (M : Mat) := accepts M (M.length-1)

theorem formula (h : Base M L) (ha : Atomic M)
    (hb : Large b) (he : spArg z z (raw M L) = b)
    (hs : sh z one b = b) (hu : (valuation (expand M 2)).o (0+L) = input b 0) (n : Nat) :
    Good (expand M (n+2)) ∧ evaluate (expand M (n+2)) = stage b n := by
  have ht (i) : transport M 0 (0+L) (stage b i) = input b (i+1) := by
    simp only [transport,h.v₀,h.v₁,updates hs]
  have hh := h.loop h.good hu ht (apply_raw hb h.ot h.high he)
    (fun i => hb.shelf_ot 0 i) (fun i q hq => (below b i).le.trans (h.bound _ hq)) n
  have hv := h.standard_step (n+2)
  rw [Weak.atomic_root (h.atomic ha (by omega)) hv.1 hv.2]
  exact ⟨hh.1,hh.2.2⟩

theorem between (hb : Large b) (n : Nat) :
    fs (ceiling b) (natT (n+1)) < stage b n ∧ stage b n < fs (ceiling b) (natT (n+2)) := by
  rw [sequence,sequence]
  exact ⟨Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(show z < Lift.W by decide).trans_le hb.mass.ge⟩)),
    Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (Nat.lt_succ_self _))))⟩

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M L = true) :
    Remaining.At M ∧ ∀ n, Good (expand M (n+2)) ∧ evaluate (expand M (n+2)) = stage (arg M L) n := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hh,ho⟩,hb⟩,hm⟩,hp⟩,ht⟩,hu⟩,hv⟩ := h
  have hl : Large (arg M L) := ⟨⟨ho,hb,hm⟩,hp⟩
  have he := formula (Direct.base_of hs hh) ha hl rfl ht hu
  refine ⟨?_,he⟩
  have hc : cof (app (arg M L) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have hw : cof (ceiling (arg M L)) = .omega := (omega_psi _ hc 0).1
  unfold Remaining.At
  rw [hv]
  refine ⟨hl.valid,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [(he n).2]
  obtain ⟨hx,hy⟩ := between hl n
  exact ⟨((Nested.increasing hw (Nat.lt_succ_self _)).trans hx).le,
    hy.trans (Normal.omega_ot hl.valid hw _).2⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := (sound hs ha h).1

#print axioms found_sound
#print axioms formula
end High
end Ytosk.Inverse.ThirdRow

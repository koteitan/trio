import Inverse.VaultRisingPath

/-! # All-copy induction for a moving subscript below the root -/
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

open Socket.Path (spine quiet)
variable {K : List Nat}

structure Route (M : Mat) (r L : Nat) (v b c : T) : Prop extends Case M r L where
  path : Path (lower M) (r+L) r (valuation M) v b c
  start : (valuation (expand M 2)).o (r+L) = input v b c 0
  sub : (valuation (expand M 2)).v r = v
  next : (valuation (expand M 2)).v (r+L) = succ v
  good : Good (expand M 2)
  ot : isOT (evaluate M) = true
  cf : cof (evaluate M) = .omega

namespace Route
variable (h : Route M r L v b c)
include h

theorem equations (n : Nat) :
    Socket.Partial (lower M) (r+L) (valuation (expand M (n+2))) := by
  have hn : 2 ≤ n+2 := by omega
  rw [← h.first hn];exact (h.cut hn).partial_read

theorem iterate (n : Nat) : Good (expand M (n+2)) ∧
    (valuation (expand M (n+2))).o (r+L) = input v b c n := by
  induction n with
  | zero => exact ⟨h.good,h.start⟩
  | succ n ih =>
    obtain ⟨he,ht⟩ := h.copied (by omega : 2 ≤ n+2) ih.1
    rw [h.path.live (h.equations n) ih.2 (by have := h.pos;omega)] at he
    simp only [transport,Live,h.sub,h.next,h.path.data.update] at he
    refine ⟨?_,he⟩
    have hn : 2 ≤ n+3 := by omega
    have hh (i) (hi : i < (expand M (n+3)).length) :
        ValidAt (expand M (n+3)) (valuation (expand M (n+3))) i := by
      rcases lt_or_ge i (r+L) with hl|hl
      · rw [Direct.cut_valid (h.cut hn) hl,h.first hn]
        exact h.path.front_valid (h.equations (n+1)) he hl
      exact ht i hl hi
    exact ⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi).2.1,fun i hi => (hh i hi).2.2⟩

theorem bracket (ha : Atomic M) (n : Nat) :
    Band (evaluate M) (evaluate (expand M (n+2))) (level v n) := by
  have hs := h.standard_step (n+2)
  rw [Weak.atomic_root ha h.std.1 h.std.2,Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2]
  exact (h.path.along (h.equations n) (h.iterate n).2 (by have := h.pos;omega) h.path.root).1.band

theorem covers (ha : Atomic M) : Remaining.At M := by
  refine ⟨h.ot,fun n => ⟨n+2,le_rfl,?_⟩⟩
  have hh := h.bracket ha n
  exact ⟨(Nested.increasing h.cf (by unfold level;omega : n < level v n)).le.trans hh.low,
    hh.high.1.trans (Normal.omega_ot h.ot h.cf _).2⟩

#print axioms iterate
#print axioms covers
end Route

def data (v b c : T) :=
  isOT v && decide (app (base v) (natT (offset v)) = v) &&
    decide (sh v (succ v) b = b) && decide (∀ q ∈ summands b, Om (index v) ≤ q) &&
    isOT (psi z b z) && decide (c ≤ b) && decide (sh v (succ v) c = c) && isOT (psi z c z) && decide (∀ q ∈ comps z v, q ≤ b)

def path (P : Mat) (p r : Nat) (ρ : Valn) (v b c : T) :=
  data v b c && Horizontal.fixed P (spine P) && spine P p && spine P 0 && spine P r &&
    decide ((valuation P).v r = v) && decide (ρ.o r = Full v b v) &&
    (List.range p).all (test P p r ρ v b)

def accepts (M : Mat) (r L : Nat) (v b c : T) :=
  let N := expand M 2
  let σ := valuation N
  decide (r+L+1 = M.length) && decide (0 < L) && decide (par M 2 (r+L) = some r) &&
    path (lower M) (r+L) r (valuation M) v b c &&
    decide (σ.o (r+L) = input v b c 0) && decide (σ.v r = v) && decide (σ.v (r+L) = succ v) &&
    Horizontal.good N σ && isOT (evaluate M) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 2 p with
  | none => false
  | some r =>
    let σ := valuation (expand M 2)
    match σ.o p with
    | z => false
    | psi _ c _ => accepts M r (p-r) (σ.v r) (Horizontal.lead ((valuation M).o r)) c

theorem route_of (hs : standard M) (ht : accepts M r L v b c = true) : Route M r L v b c := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,ha⟩,hu⟩,hv⟩,hn⟩,hg⟩,ho⟩,hc⟩ := ht
  have h : Case M r L := ⟨hs,hl,hp,hr⟩
  refine ⟨h,?_,hu,hv,hn,Horizontal.good_of hg,ho,hc⟩
  simp only [path,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hf⟩,he⟩,h₀⟩,hm⟩,hsub⟩,ht⟩,hrows⟩ := ha
  have hN := h.cut (le_refl 2)
  have hh := h.first (le_refl 2)
  refine ⟨by rw [← hh];exact Sibling.take hN.std,
    by rw [← hh,List.length_take,Nat.min_eq_left hN.size],
    by rw [← hh,entry_take _ _ (by omega),hN.zero],hf,he,h₀,hm,hsub,ht,?_,hrows⟩
  simp only [data,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩ := hd
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (hh : found M = true) :
    Remaining.At M := by
  unfold found at hh
  dsimp only at hh
  split at hh
  · contradiction
  split at hh
  · contradiction
  exact (route_of hs hh).covers ha

#print axioms found_sound
end Rising
end Ytosk.Inverse.ThirdRow

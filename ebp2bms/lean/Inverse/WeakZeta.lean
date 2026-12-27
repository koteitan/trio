import Inverse.WeakInsertRank

/-! # Zeta numbers in the order on standard three-row matrices -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Cap
open Copies (Prefix)
variable {R N : Mat}

open Googology Googology.Notation.ExBuchholz Ordinal
open Epsilon (Points number number_rank)
open Low (put series)
open scoped Ordinal
variable {X Y : Points} {α β : Ordinal.{0}}

def Zeta (α : Ordinal.{0}) := Ord.eps α = α

def Accumulation (α : Ordinal.{0}) :=
  Zeta α ∧ ∀ β < α, ∃ γ, β < γ ∧ γ < α ∧ Zeta γ

def Boundary.point (h : Boundary A) : Points := ⟨A,h.large⟩

theorem num_le (X : Points) : number X ≤ rank X.1 :=
  (Ord.self_le_eps _).trans_eq (number_rank X).symm

theorem Boundary.step_rank (h : Boundary A) (n : Nat) :
    rank (trio.step h.cap (n+1)) =
      Ord.eps (number h.point + ω ^ rank (trio.step h.cap n)) := by
  have he : (trio.step h.cap (n+1)).1 = put A.1 (trio.step h.cap n).1 :=
    Low.limit_step h.large.atomic ((sInvX_std' h.standard.1).resolve_left h.standard.2) n
  let Y : Points := ⟨trio.step h.cap (n+1),by rw [he];exact put_large h.large _⟩
  exact (number_rank Y).trans (congrArg Ord.eps (index_put (X := h.point) (Y := Y) _ he))

theorem Boundary.number_cap (h : Boundary A) : number h.next.point = rank h.cap := by
  refine le_antisymm (num_le h.next.point) ?_
  rw [BMRank.eqn _ h.next.large.atomic.1]
  apply Ordinal.iSup_le
  intro n
  apply Order.succ_le_of_lt
  apply Ord.eps_strictMono.lt_iff_lt.mp
  rw [← number_rank]
  have hl : rank (trio.step h.cap (n+1)) < rank h.cap :=
    BMRank.decrease ⟨h.next.large.atomic.1,_,rfl⟩
  rw [h.step_rank] at hl
  exact lt_of_le_of_lt (Ord.eps_mono
    ((right_le_opow _ one_lt_omega0).trans le_add_self)) hl

theorem Boundary.fixed (h : Boundary A) : Zeta (rank h.cap) :=
  (congrArg Ord.eps h.number_cap.symm).trans (number_rank h.next.point).symm

theorem Boundary.least (h : Boundary A) (hz : Zeta α) (hl : rank A < α) :
    rank h.cap ≤ α := by
  rw [BMRank.eqn _ h.next.large.atomic.1]
  apply Ordinal.iSup_le
  intro n
  apply Order.succ_le_of_lt
  induction n with
  | zero =>
    have he : (trio.step h.cap 0).1 = [] := by
      change expand (limit A.1) 0 = _
      rw [Low.limit_expand h.large.atomic ((sInvX_std' h.standard.1).resolve_left h.standard.2)]
      rfl
    rw [BMRank.empty he]
    exact zero_le.trans_lt hl
  | succ n ih =>
    rw [h.step_rank]
    have ho : ω ^ α = α := by
      conv_lhs => rw [← show Ord.eps α = α from hz]
      exact (Ord.opow_eps α).trans hz
    have hp : IsPrincipal (· + ·) α := hz ▸ Ord.isPrincipal_add_eps α
    exact (Ord.eps_strictMono (hp ((num_le h.point).trans_lt hl)
      (((opow_lt_opow_iff_right one_lt_omega0).mpr ih).trans_eq ho))).trans_eq hz

theorem Pending.nearby (h : Pending A) (hl : α < rank A) :
    ∃ B : trio.State, ∃ g : Boundary B, α < rank g.cap ∧ rank g.cap < rank A := by
  obtain ⟨B,hb,hα,hf,hu⟩ := h.1.nearby hl h.2.1
  by_cases hc : Clean B.1
  · let g : Boundary B := ⟨hb,hc,hf⟩
    exact ⟨B,g,hα.trans g.lt,h.2.2 B g hu⟩
  obtain ⟨D,g,hd,hg⟩ := cover hb hf hc
  exact ⟨D,g,hα.trans hg,h.2.2 D g (hd.trans hu)⟩

theorem Pending.fixed (h : Pending A) : Zeta (rank A) := by
  suffices number h.1.point = rank A from
    (congrArg Ord.eps this.symm).trans (number_rank h.1.point).symm
  refine le_antisymm (num_le h.1.point) (le_of_not_gt fun he => ?_)
  obtain ⟨B,g,hl,hu⟩ := h.nearby he
  have hm : number g.next.point < number h.1.point := number_lt.mpr hu
  rw [g.number_cap] at hm
  exact hl.not_ge hm.le

theorem Boundary.of_fixed (hh : rank Fan.summit < rank A) (hz : Zeta (rank A)) : Boundary A := by
  have hl : Fixed.Large A.1 := (Epsilon.iff_large A).mp (by
    unfold Epsilon.Fixed
    conv_lhs => rw [← show Ord.eps (rank A) = rank A from hz]
    exact (Ord.opow_eps _).trans hz)
  refine ⟨hl,?_,hh.le⟩
  by_contra hc
  obtain ⟨B,g,hb,hu⟩ := cover hl hh.le hc
  exact hu.not_ge (g.least hz hb)

theorem pending_rank : Pending A ↔ rank Fan.summit < rank A ∧ Accumulation (rank A) := by
  constructor
  · intro h
    refine ⟨h.2.1,h.fixed,fun α hl => ?_⟩
    obtain ⟨B,g,h1,h2⟩ := h.nearby hl
    exact ⟨_,h1,h2,g.fixed⟩
  rintro ⟨hh,hz,hl⟩
  refine ⟨Boundary.of_fixed hh hz,hh,fun B g hb => ?_⟩
  obtain ⟨β,hβ,hu,hz'⟩ := hl _ hb
  exact (g.least hz' hβ).trans_lt hu

theorem zeta_iff : Complete ↔ ∀ A, Earlier A → rank Fan.summit < rank A →
    Accumulation (rank A) → Correct A := by
  rw [rank_iff]
  exact ⟨fun h A ih hl hc => h A ih (pending_rank.mpr ⟨hl,hc⟩),
    fun h A ih hc => h A ih (pending_rank.mp hc).1 (pending_rank.mp hc).2⟩

#print axioms Boundary.step_rank
#print axioms Boundary.fixed
#print axioms Boundary.least
#print axioms pending_rank
#print axioms zeta_iff
end Cap
end Ytosk.Inverse.Weak

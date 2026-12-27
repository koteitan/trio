import Inverse.VaultFrame

/-! # Well-formedness above a nonempty initial tower -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

theorem sub_comps {q : T} (h : q ∈ comps z x) (j : Nat) : q ∈ comps z (tw x j) := by
  induction j with
  | zero => exact h
  | succ j ih => simp [tw,comps,lt_z_false,ih]

theorem under (d : Placed k L) (hk : 0 < k) : unit L < tw (Layers.base L 1) k := by
  obtain _|k := k
  · contradiction
  have hh := Layers.base_lt d 1
  rw [at_one] at hh
  exact hh.trans (high_gt d k 0)

theorem valid (d : Placed k L) (hk : 0 < k) (hx : x = one ∨ x = Om one) :
    isOT (wrap k L x) = true := by
  have hd : Continuity.Seed k (unit L) := d.arg_small.1.outer d.arg_small.2
  have hp := (z_lt_psi _ _ _).trans hd.pos
  have h₁ : isOT (psi (unit L) x z) = true := by
    rcases hx with rfl|rfl
    · refine isOT_psi_iff.mpr ⟨hd.single.1,rfl,rfl,z_le _,?_⟩
      simp [one,comps,show lt z (unit L) = true from hp]
    refine isOT_psi_iff.mpr ⟨hd.single.1,rfl,rfl,z_le _,?_⟩
    simp [Om,comps,show lt one (unit L) = true from hd.pos]
  have hh := large d
  have hb : psi (unit L) x z < high L k 1 := psi_lt_psi_z_iff.mpr (.inl (under d hk))
  have ho := isOT_app_of hh.mass.ot h₁ (fun q hq => by rw [List.mem_singleton.mp hq];exact hb.le)
  refine isOT_psi_iff.mpr ⟨rfl,ho,rfl,z_le _,?_⟩
  intro q hq
  apply lt_of_le_of_lt _ (lt_app_of (by simp))
  rw [comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · exact (comps_lt hh.outer q hq).le
  simp [comps,lt_z_false] at hq
  rcases hq with rfl|hq|hq
  · rcases hx with rfl|rfl
    · exact (by decide : one ≤ Lift.W).trans hh.mass.ge
    exact (high_gt d _ _).le
  · have hz : q = z := by rcases hx with rfl|rfl <;> simp [Om,one,comps] at hq <;> tauto
    rw [hz];exact z_le _
  apply (comps_lt hh.outer _ _).le
  rw [high,at_one]
  exact sub_comps hq _

theorem insert (h : Placed k L) (hk : 0 < k) (ht : March.Data M x) (ha : Atomic M)
    (hs : standard (Groups.chain k L ++ liftBy 2 M)) (ho : isOT (wrap k L x) = true) :
    Atomic (Groups.chain k L ++ liftBy 2 M) ∧
      March.Data (Groups.chain k L ++ liftBy 2 M) (wrap k L x) := by
  let N := Groups.chain k L ++ liftBy 2 M
  have hc := consistent hs.1 hs.2
  have f := frame h (Vault.Tags.child ha ht.std) hc
  have hh : Woods.Ground N (Groups.chain k L) M 1 := by
    have hl : (Groups.chain k L).length+M.length = N.length := by simp [N,lift_length]
    refine ⟨hl.le,?_,by simp [Layers.chain_size,Layers.size,span],ht.inv,fun h => (hl.not_lt h).elim⟩
    rw [hl,List.take_length,Groups.slice_shift]
    simp [N,lift_shift]
  have he := March.values hh ht hc
  rw [ha.roots_eq ht.std.1,List.map_singleton,List.map_singleton,Nat.add_zero] at he
  have hv : (valuation N).o (endAt k L) = x := by
    have hne : x ≠ z := by intro hz;rw [hz] at he;contradiction
    cases x with
    | z => contradiction
    | psi a b c =>
      rw [summands,List.cons.injEq] at he
      have hz : c = z := by cases c <;> first | rfl | cases he.2
      subst c
      exact he.1
  have he' := f.eval h hk hs hc hv ho
  rw [Weak.atomic_root f.initial.atom hs.1 hs.2] at he'
  rw [← he']
  exact ⟨f.initial.atom,hs,Forest.atom hc f.initial.atom hs.1 hs.2 (by rw [he'];exact ho)⟩


#print axioms valid
#print axioms insert
end Ytosk.Inverse.Incline


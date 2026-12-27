import Inverse.VaultLocalCut

/-! # Bounds on an arbitrary right branch, given bounds at the cut -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Local
open ALbE LB
variable (h : Cut M r)
include h

theorem propagate (ha : Atomic M) (hg : Good3 M (valuation M))
    (hs : Socket.Partial (M.take (r+1)) r σ)
    (ht : ∀ i, i < r → Single (σ.o i) ∧ isOT (σ.v i) = true)
    (hb : RO x ((valuation M).o r) (σ.o r))
    (hy : ∀ s, (valuation M).o r ≠ psi s z z) :
    RO x ((valuation M).o 0) (σ.o 0) := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · exact hb
  have hs₀ := Sibling.take (i:=r+1) h.std
  have I := ((sInvX_std' hs₀.1).resolve_left hs₀.2).toSInv
  have ha₀ : Atomic (M.take (r+1)) := by
    refine ⟨List.length_pos_iff.mp (by rw [← len h];omega),?_⟩
    intro i hi hj
    rw [← len h] at hj
    rw [entry_take M 0 hj]
    exact ha.2 i hi (hj.trans_le h.size)
  obtain ⟨q,hq⟩ := par0_exists (M := M.take (r+1)) (a:=r)
    ⟨0,hr,by rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      ((sInvX_std' h.std.1).resolve_left h.std.2).e00];exact ha.2 _ hr h.size⟩
  have hc : chain M r true 0 :=
    ⟨dep_anc_x I.uat I.z2 I.r12 I.bumpE2 (len h) (zero h)
      (Horizontal.Local.ancestor hs₀ ha₀ (by rw [← len h];omega)),.inl hr⟩
  have ho {i} (hi : chain M r true i) (he : i ≠ r) : i < r :=
    hi.2.resolve_right (fun hv => he hv.2)
  have hv {i} (hi : chain M r false i) : i < r :=
    hi.2.resolve_right (fun he => Bool.noConfusion he.1)
  obtain ⟨rk,hm⟩ := rk_std h.std.1 h.std.2
  refine (lb_engine_chain' (σ:=σ) (η:=x) (D:=changed M r) (E:=chain M r)
    (Bo:=fun i => i=r) (Bv:=fun _ => False) (consistent h.std.1 h.std.2) hg hm h.size
    (fun _ _ hi => hi.2.elim (fun hh => by omega) (fun hh => by rw [hh.2];omega))
    (fun _ hi => (off h hs hi).1) (fun _ hi => (off h hs hi).2)
    (by rintro i rfl;exact hb) (fun _ hf => hf.elim)
    (fun i hi he => (hs i (ho hi he)).1.trans (h.same_o (ho hi he)))
    (fun i hi _ => (hs i (hv hi)).2.trans (h.same_v (hv hi)))
    (fun _ hi he => shapeO h hq (ho hi he) hi.1) (fun _ hi _ => shapeV h hq (hv hi) hi.1)
    ?_ (fun _ hi => (ht _ (hv hi)).2) ?_).1 _ hc
  · intro i hi
    rcases hi.2 with hl|⟨_,rfl⟩
    · exact (ht i hl).1
    exact hb.single.2
  rintro i K j R _ _ _ _ rfl
  exact .inr (.inr (fun s hh => (hy s hh).elim))

#print axioms propagate
end Local
end Ytosk.Inverse.ThirdRow


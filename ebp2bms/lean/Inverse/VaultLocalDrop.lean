import Inverse.VaultLocalGrand
import Inverse.VaultLocalParent

/-! # One fixed comparison suffices for the row-zero upper bounds at every n ≥ 3 -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)

def weight (M : Mat) (r p : Nat) (ρ : Valn) :=
  omega (sumN ((children (M.take p) r).map ρ.o))

def Drop (M : Mat) (r p : Nat) : Prop :=
  ∀ g, par M 0 r = some g → col M r = bump M g → r < p-1 → upg M (p-1) ≠ none →
    weight M r p (valuation (M.take p)) ≤ weight M r p (valuation M)

variable (h : Case M r L)
include h

theorem dropped (hp : par M 0 r = some g) (hb : col M r = bump M g)
    (hd : Drop M r (r+L)) :
    weight M r (r+L) (valuation (M.take (r+L))) ≤ weight M r (r+L) (valuation M) := by
  by_cases hu : r < r+L-1 → upg M (r+L-1) = none
  · have I := h.inv
    have hs := Sibling.take (i:=r+L) h.std
    obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
    have he := children_r_take_same h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par h.zero hu
      (consistent h.std.1 h.std.2) h.good (consistent hs.1 hs.2) hr
    unfold weight
    rw [he]
  push Not at hu
  exact hd _ hp hb hu.1 hu.2

theorem last_weight (hn : 2 ≤ n) (hp : par M 0 r = some g) (hb : col M r = bump M g) :
    bumpTerm (copies M r L n) (valuation (copies M r L n)) g (r+(n-1)*L) =
      weight M r (r+L) (valuation (M.take (r+L))) := by
  have hk : n-1 < n := by omega
  have hl := par_lt _ _ _ _ hp
  have he : col (copies M r L n) (r+(n-1)*L) = bump (copies M r L n) g := by
    unfold copies
    rw [col_root0 h.len h.pos h.par (by omega) hk,bump_pre0 h.len h.pos h.par (by omega) (by omega),hb]
  have hu := children_copy0 h.len h.pos h.par (by omega : 1 ≤ n) hk h.pos
  rw [Nat.add_zero,Nat.add_zero] at hu
  rw [bumpTerm,if_pos he,weight]
  change omega (sumN ((children (TRIO.gexp M r L 0 0 n) _).map _)) = _
  rw [hu,List.map_map,children_take]
  congr 2
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj,ht⟩ := List.mem_filter.mp hj
  have := (mem_children hj).1
  have := of_decide_eq_true ht
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
  have hq : q < L := by omega
  have hnL : (n-1)*L+L=n*L := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
  have hi : r+((n-1)*L+q) < (copies M r L n).length := by rw [h.length];omega
  rw [Function.comp_apply,shk_B,(h.values hn _ hi).1 (by rintro ⟨hl,_⟩;omega),tau_o_last hq]

theorem upper (k : Nat)
    (hn : Good3 (copies M r L (k+3)) (valuation (copies M r L (k+3))))
    (hd : Drop M r (r+L)) :
    Upper M r (valuation M) (valuation (copies M r L (k+3))) := by
  let σ := valuation (copies M r L (k+3))
  let ρ := valuation M
  have hs := h.standard_step (k+3)
  have hc := consistent h.std.1 h.std.2
  have hd' := consistent hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  have I := h.inv
  have hn' : 2 ≤ k+3 := by omega
  have hv := h.values hn'
  have off : ∀ i, i < r → (¬ DepX M (r+L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r+L) false i → σ.v i = ρ.v i) := by
    intro i hi
    have ht := hv i (h.inside hi)
    exact ⟨fun hh => (ht.1 (fun he => hh he.2)).trans (tau_o_lt hi),
      fun hh => (ht.2 (fun he => hh he.2)).trans (tau_v_lt hi)⟩
  have mid : ∀ j q, j+1 < k+3 → 0 < q → q < L → σ.o (r+(j*L+q)) = ρ.o (r+q) := by
    intro j q hj hq ht
    have hl := Nat.mul_le_mul_right L hj.le
    rw [Nat.succ_mul] at hl
    exact ((hv _ (by rw [h.length];omega : r+(j*L+q) < (copies M r L (k+3)).length)).1
      (fun he => by omega)).trans (tau_o_mid hj ht hq)
  have root : ∀ j, j+1 < k+3 → σ.o (r+j*L) = omid M r L ρ := by
    intro j hj
    rw [show σ.o _ = _ from h.root hn' (by omega : j < k+3),if_pos hj]
  have he : k+3 = k+1+2 := by omega
  constructor
  · exact fun _ hp hb => (counted_lt h (by omega : 3 ≤ k+3) hn hp hb).le
  · intro g hp hb
    apply LB.t0_strict_B h.len h.pos h.par (by omega : 1 ≤ k+3) I.r0p I.z2 I.sibDec I.z1c
      I.uat I.uab I.r12 I.bumpE2 h.zero h.e2 hn' hc h.good hd' hn he off mid hp hb
    exact (last_weight h hn' hp hb).trans_le (dropped h hp hb hd)
  intro g p hp hpg hb
  obtain ⟨hx,hj⟩ := sInvXJ_std h.std.1 h.std.2
  have hl := h.len
  have := par_lt _ _ _ _ hp
  have hc' := V3Main.SeedPF.bump_child_children_counted hx hj
    (mem_children_iff.mpr ⟨by omega,hpg⟩) hb r (mem_children_iff.mpr ⟨by omega,hp⟩)
  exact LB.t0_strict_P h.len h.pos h.par (by omega : 1 ≤ k+3) I.r0p I.z2 I.sibDec I.z1c
    I.uat I.uab I.r12 I.bumpE2 h.zero h.e2 hn' hc h.good hd' hn he off root hp hpg hb
    (last_le h (by omega) hn hp hc')

#print axioms last_weight
#print axioms upper

end Local
end Ytosk.Inverse.Horizontal

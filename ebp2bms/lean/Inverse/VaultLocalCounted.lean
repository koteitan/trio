import Inverse.VaultLocalMiddle

/-! # The last copy is bounded by a middle copy at each counted root -/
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

theorem decreasing (hs : standard N) (hg : Good3 N (valuation N)) (hl : g < N.length)
    (hi : i ∈ CL N g) (hj : j ∈ CL N g) (he : i < j) :
    (valuation N).o j ≤ (valuation N).o i := by
  obtain ⟨a,rfl⟩ := List.get_of_mem hi
  obtain ⟨b,rfl⟩ := List.get_of_mem hj
  have h := List.pairwise_map.mp (cl_vals (consistent hs.1 hs.2) hg hl).2
  apply h.rel_get_of_lt
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact h'
  · exact (lt_irrefl _ he).elim
  exact (he.not_gt ((cl_sorted N g).rel_get_of_lt h')).elim

variable (h : Case M r L)
include h

theorem tailArg (hs : (valuation (M.take (r+L))).o r = psi s y z)
    (hne : s ≠ (valuation M).v r) : y = z := by
  have ht := Sibling.take (i:=r+L) h.std
  obtain ⟨rk,hr⟩ := rk_std ht.1 ht.2
  have hc := consistent h.std.1 h.std.2
  have hc' := consistent ht.1 ht.2
  have hl := h.len
  have hi := par_lt _ _ _ _ h.par
  have hr' : r < (M.take (r+L)).length := by rw [List.length_take];omega
  have hv : ChgX M (r+L) false r := by
    by_contra hn
    obtain ⟨b,hb⟩ := o_psi_sub hc' hr'
    rw [(chg_off hl hc h.good hc' hr _ hi).2 hn,sf_ot (h.good.ot_v r (by omega))] at hb
    exact hne (psi.inj (hs.symm.trans hb)).1
  have I := h.inv
  have hh := ((chg_struct hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hv).1 rfl hi).2.1
  rw [(hc' r hr').1,WfQrL10.oRhs_sub (fun c hc => not_counted_iff (hh c hc)),
    sf,sf,sp,add_z_right] at hs
  exact (psi.inj hs).2.1.symm

theorem later (hn : 2 ≤ n) (hp : par M 0 r = some g) (hc : Counted M g r)
    (hk : 1 ≤ k) (hk' : k < n) :
    r+k*L ∈ CL (copies M r L n) g := by
  have I := h.inv
  apply List.mem_filter.mpr
  refine ⟨mem_children_iff.mpr ⟨?_,(par0_root0 h.len h.pos h.par (by omega : 1 ≤ n) hk').trans hp⟩,
    decide_eq_true (LB.counted_root0 h.len h.pos h.par h.zero I.r0p I.z2 I.sibDec I.z1c
      I.uab I.r12 hn hp hc hk hk')⟩
  rw [h.length]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hk' h.pos) _

theorem counted_lt (hn : 3 ≤ n) (hg : Good3 (copies M r L n) (valuation (copies M r L n)))
    (hp : par M 0 r = some g) (hc : Counted M g r) :
    (valuation (copies M r L n)).o g < (valuation M).o g := by
  have I := h.inv
  have hl := h.len
  have hn' : 2 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hs := h.standard_step n
  have hgr := par_lt _ _ _ _ hp
  have hv := h.values hn'
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega,hp⟩
  have hd : ¬ DepX M (r+L) false g := fun he =>
    uncnt_of_depv hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.e2 h.par (by omega) he hrg hc
  have hi (j) (hj : j < n) : r+j*L < (copies M r L n).length := by
    rw [h.length];exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj h.pos) _
  have hm (j) (hj : j+1 < n) : (valuation (copies M r L n)).o (r+j*L) = omid M r L (valuation M) := by
    rw [h.root hn' (by omega : j < n),if_pos hj]
  have hC := consistent h.std.1 h.std.2
  have hN := consistent hs.1 hs.2
  obtain ⟨B,m,_,h₁,h₂,h₃⟩ := LB.t0_og_forms h.len h.pos h.par hn₁ I.r0p I.z2 I.sibDec I.z1c I.uat
    I.uab I.r12 h.zero h.e2 hn' hC h.good hN hg hp hc
    (fun i hh he => ((hv _ (h.inside hh)).1 (fun H => he H.2)).trans (tau_o_lt hh))
    (((hv _ (h.inside hgr)).2 (fun H => hd H.2)).trans (tau_v_lt hgr)) hm
  have hlt := decreasing hs hg (h.inside hgr) (later h hn' hp hc le_rfl (by omega))
    (later h hn' hp hc (by omega : 1 ≤ n-1) (by omega))
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega : 1 < n-1) h.pos) _)
  rw [hm 1 (by omega)] at hlt
  have hmo := hg.ot_o _ (hi 1 (by omega))
  rw [hm 1 (by omega)] at hmo
  obtain ⟨hr,ho⟩ := o_r_omid h.len h.pos h.par hn₁ I.r0p I.z2 I.sibDec I.z1c I.uat I.uab
    h.zero h.e2 hn' hC h.good
  have ha := h.good.ot_o r (by omega)
  have hOld := h.good.ot_o g (by omega)
  rw [h₁,hr] at hOld
  rw [hr] at ha
  rw [ho] at hlt hmo
  rw [h₂,h₁,hr,ho]
  refine middle hOld ha hmo (single_o hN hg (hi _ (by omega : n-1 < n))) (by rcases h₃ with h|h <;> omega) hlt ?_
  intro s y he hne
  rw [h.root hn' (by omega : n-1 < n),if_neg (by omega)] at he
  exact tailArg h he hne

#print axioms counted_lt

end Local
end Ytosk.Inverse.Horizontal

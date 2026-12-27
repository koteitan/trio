import Inverse.VaultLocalDiagonal

/-! # A direct parent stays below the original value once its seed does -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

open WfQrL4 V3Main.SeedPF

omit h in
theorem high (ho : isOT b = true) (hb : cof b = .big μ) :
    (split b (psi (succ μ) z z)).2 = z := by
  induction b with
  | z => contradiction
  | psi a y c _ _ ih =>
    have he := cof_big_head_index ho hb rfl
    have hh : ¬ lt (psi a y z) (psi (succ μ) z z) = true := by
      intro hx
      rcases psi_lt_psi_z_iff.mp hx with hv | ⟨_,hv⟩
      · exact he.not_ge (lt_succ_iff.mp hv)
      exact T.not_lt_z _ hv
    rw [split,if_neg hh]
    cases c with
    | z => rfl
    | psi _ _ _ => exact ih (isOT_rest ho) hb

omit h in
theorem cap {B y : T} (ho : isOT (psi μ w z) = true) (hw : cof w = .big μ)
    (he : w = add B (psi (succ μ) z z))
    (hy : isOT (psi μ y z) = true) (hl : psi μ y z ≤ psi μ w z) :
    step μ B μ y z ≤ w := by
  by_cases ht : LB.Trig μ B μ y
  · rw [LB.step_trig ht]
    have hl' : y ≤ w := le_of_not_gt (fun hx =>
      hl.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hx⟩)))
    have hh := H_nolo ho (high (isOT_arg ho) hw)
    rcases hl'.eq_or_lt with rfl|hr
    · exact hh.le
    exact (H_lt_H hy ho hr).le.trans hh.le
  rw [LB.step_notrig ht,he]
  exact add_le_add_left _ (psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _))).le

theorem direct (hg : Good3 M (valuation M)) (hp : par M 0 (r+L) = some r)
    (hs : Socket.Partial M (r+L) σ) (ho : isOT (σ.o (r+L)) = true)
    (hy : ∃ y, σ.o (r+L) = psi ((valuation M).v r) y z)
    (hu : σ.o (r+L) ≤ (valuation M).o r) : σ.o r ≤ (valuation M).o r := by
  have I := h.inv
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  have hr := par_lt _ _ _ _ hp
  have hrM : r < M.length := by omega
  have hxr : r+L ∈ children M r := mem_children_iff.mpr ⟨by omega,hp⟩
  let K := (children M r).filter (fun i => decide (i < r+L))
  have hk : children M r = K ++ [r+L] := children_split_x hl hxr
  have hb : col M (r+L) ≠ bump M r := fun he => by
    have ht : entry M 2 (r+L) = 1 := e2_of_col he
    rw [h.zero] at ht;contradiction
  have hn : ¬ (isUpg M (r+L) = true ∧ topped M (r+L) = true) := by
    rw [isUpg_x0 hl h.pos hp h.zero];simp
  have hprev : ∀ i ∈ K, cnt M σ r i = cnt M (valuation M) r i := by
    intro i hi
    obtain ⟨hi',he⟩ := List.mem_filter.mp hi
    have ht := of_decide_eq_true he
    have hd : ¬ DepX M (r+L) true i := fun hd =>
      nodep_sib hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.zero hp (.refl _)
        (by intro hh;omega) _ _ le_rfl hi' ht _ _ hd (.refl _)
    exact cnt_eq_of Iff.rfl ((unaffected h hs ht).1 hd).symm
  have he := o_last_t1 hl hc hg h.par (by have := par1_entry_lt h.par;omega) h.zero
  obtain ⟨y,hy⟩ := hy
  have hle : σ.o (r+L) ≤ (valuation M).o (r+L) := by
    rw [he,hy];exact (psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _))).le
  have hpair := hg.dec r hrM
  rw [cvals_split hk hb hn (by simp) (by rw [he];simp),List.pairwise_append] at hpair
  have hf := oRhs_frame_gen hrM hk hb hn (by simp) (frozen h hs) hprev rfl
    (hg.ot_v _ hrM) (fun t ht => cnt_single hc hg r t
      (by rw [hk,List.map_append];exact List.mem_append_left _ ht)) ⟨ho,_,_,hy⟩
    (List.pairwise_append.mpr ⟨hpair.1,by simp,by
      intro a ha b hb'
      obtain rfl := List.mem_singleton.mp hb'
      exact hle.trans (hpair.2.2 _ ha _ (by simp))⟩)
  have hf' := o_frame_eq hc hg hrM hk hb hn (by simp)
  obtain ⟨w,hw,_,hcw,_⟩ := diagonal h hg
  rw [he,spArg_single,step_leaf] at hf'
  have hw' := hg.ot_o r hrM
  rw [hw] at hw' hu
  rw [hy] at hu ho
  rw [(hs r hr).1,hf,hy,spArg_single,hw]
  exact psi_arg_le (cap hw' hcw (T.psi.inj (hw.symm.trans hf')).2.1 ho hu)

#print axioms direct
end Local
end Ytosk.Inverse.Pivot

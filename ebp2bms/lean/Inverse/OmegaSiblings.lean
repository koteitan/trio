import Inverse.OmegaFold
import Ytosk.V3T0Sh3

/-! # Location of omega subscripts among siblings -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)
open OmegaTower (top matrixAt)
open Forest (Earlier Atomic Certified)
variable {D E : trio.State} {u : Mode}

theorem siblings (hs : SInvX M) (hi : i ∈ children M p) (hj : j ∈ children M p)
    (hl : i < j) :
    entry M 1 j ≤ entry M 1 i ∧ (entry M 1 j = entry M 1 i → entry M 2 j ≤ entry M 2 i) := by
  have hh := AC2.sib_le_lt hs.toSInv.sibDec hi hj hl
  rw [colLe,col_eq_entries,col_eq_entries,hs.r0p _ _ (mem_children_iff.mp hi).2,
    hs.r0p _ _ (mem_children_iff.mp hj).2] at hh
  simp only [lt_self_iff_false,true_and,false_or] at hh
  omega

theorem inherit_high (hs : SInvX M) (hi : i+1 < M.length) (hp : par M 1 i = some p)
    (hd : entry M 2 d = 1) (h0 : par M 0 d = some p) (he : entry M 1 d = entry M 1 i)
    (ha : Anc0 M d i) (hu : entry M 0 d < entry M 0 (i+1)) : High M i := by
  by_cases h2 : entry M 2 i = 1
  · exact .inl h2
  have hl := par1_entry_lt hp
  have hm := e2_r_zero hp (anc0_of_par _ _ _ _ hp) (par_lt _ _ _ _ hp).ne hs.z2 hs.toSInv.z1c
  have hp' : par M 1 d = some p := by
    rw [par,h0,climb,if_pos (by rw [decide_eq_true_eq];exact hl.trans_eq he.symm)]
  refine .inr ⟨d,upg_of_anc_target hi (by omega) (by have := hs.z2 i;omega) hp hp' ?_ ha ?_ ?_⟩
  · rw [col_eq_entries,hs.r0p _ _ h0,he,hd,hm]
  · rintro rfl;contradiction
  · rwa [← hs.r0p _ _ h0]

theorem Track.parent_high (h : Track M m f) (hs : SInvX M) (hj : j < M.length)
    (hp : par M 0 j = some i) (h2 : entry M 2 j = 0) (hu : High M j) :
    High M i ∧ entry M 1 j = entry M 1 i := by
  obtain ⟨k,hk⟩ := hu.resolve_left (by omega)
  obtain ⟨p,d,hp',h0,ha,he,hd⟩ := upgrade_start hs hj hk
  have hdj : d ≠ j := by rintro rfl;omega
  have hi := par_lt _ _ _ _ hp
  have hh := anc0_par ha hdj hp
  have hw := h.walk hj ha (h.start (ha.le.trans_lt hj) hd) (fun u hu hv => by
    rw [he];exact par1_between hp' _ hv ((par_lt _ _ _ _ h0).trans_le hu.le))
  have hei := (hw.2.2.resolve_left hdj.symm) i hp
  have ht := par1_entry_lt hp'
  obtain ⟨q,hq⟩ := par1_exists hs.e00 hs.r01 (j := i) (by omega)
  have hq' := par1_same_of_eq hj hp hei.symm hq
  rw [hp'] at hq'
  cases hq'
  refine ⟨inherit_high hs (by omega) hq hd h0 (he.trans hei.symm) hh ?_,hei.symm⟩
  have := hh.le
  exact anc0_interval ha _ (by omega) (by omega)

theorem Track.earlier_high (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hi : i ∈ children M p) (hj : j ∈ children M p) (hl : i < j) (hu : High M j) :
    High M i := by
  obtain ⟨he,h2⟩ := siblings hs hi hj hl
  obtain ⟨hil,hip⟩ := mem_children_iff.mp hi
  obtain ⟨hjl,hjp⟩ := mem_children_iff.mp hj
  have hr := hs.r1s _ _ hip
  have hz := hs.z2 i
  have hz' := hs.z2 j
  by_cases h2j : entry M 2 j = 1
  · have hj' := hJ _ _ (by omega : entry M 2 j ≠ 0) hjp
    have hn : entry M 1 p ≠ entry M 1 j := by
      intro he'
      apply h.no_bump hs.toSInv hj
      rw [col_eq_entries,bump,hs.r0p _ _ hjp,h2j,he']
    left;have := h2 (by omega);omega
  obtain ⟨hh,h1⟩ := h.parent_high hs hjl hjp (by omega) hu
  have ha := (h.active hs hJ ((par_lt _ _ _ _ hip).trans hil) hh).1
  have he' := (h.edge hil hip ha (by omega)).1
  obtain ⟨k,hk⟩ := hu.resolve_left h2j
  obtain ⟨r,d,hr',hd,had,hed,h2d⟩ := upgrade_start hs hjl hk
  have hdp := anc0_par had (show d ≠ j by rintro rfl;omega) hjp
  have ht := par1_entry_lt hr'
  obtain ⟨q,hq⟩ := par1_exists hs.e00 hs.r01 (j := p) (by omega)
  have hh' := par1_same_of_eq hjl hjp h1 hq
  rw [hr'] at hh'
  cases hh'
  refine inherit_high hs (by omega) (par1_same_of_eq hil hip he'.symm hq) h2d hd
    (by omega) (.step hip hdp) ?_
  have := hdp.le
  have := par_lt _ _ _ _ hip
  exact anc0_interval had _ (by omega) (by omega)

theorem subscripts_sorted (h : rank A < rank wall) (hc : Cons A.1 ρ) (hr : Rk A.1 rk)
    (hi : i ∈ children A.1 p) (hj : j ∈ children A.1 p) (hl : i < j) :
    ρ.v j ≤ ρ.v i := by
  obtain ⟨m,f,h⟩ := safe_iff.mpr h
  obtain ⟨hs,hJ⟩ := sInvXJ_std A.2.1 A.2.2
  have hv := subscript h hs hJ hc hr (mem_children hi).2
  have hw := subscript h hs hJ hc hr (mem_children hj).2
  rcases hv with ⟨_,hv⟩|⟨hn,hv⟩
  · rw [hv]
    exact subscript_le (A := A) ⟨m,f,h⟩ hc hr (mem_children hj).2
  have hh := (hw.resolve_left (fun h' => hn (h.earlier_high hs hJ hi hj hl h'.1))).2
  rw [hh,hv]
  exact Ytosk.Inverse.Strip.mono.monotone (siblings hs hi hj hl).1

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.subscripts_sorted

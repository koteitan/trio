import Inverse.VaultLocalThird

/-! # All three rows reduce to a finite check with an arbitrary starting offset -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

variable {s : Nat}

def audit (M : Mat) (k s : Nat) :=
  let p := M.length-1
  let t := TRIO.srow M p
  match par M t p with
  | none => false
  | some r =>
    if t = 0 then Horizontal.Local.test M r (k+1)
    else if t = 1 then Pivot.Local.test M r (p-r) s (k+1)
    else ThirdRow.Local.test M r k s

theorem passed (hs : standard M) (hlg : Fixed.Large M) (hc : audit M k s = true) :
    ∃ j, Band M (k+1) j := by
  have hz := hlg.last
  have ha := hlg.atomic
  have hf := hlg.free (M.length-1) (by have := hlg.length;omega)
  have hX := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨r,hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  have hl := par_lt _ _ _ _ hr
  let L := M.length-1-r
  have hp : 0 < L := by unfold L;omega
  have ht : r+L+1 = M.length := by unfold L;omega
  have he : M.length-1 = r+L := by omega
  unfold audit at hc
  dsimp only at hc
  rw [hr] at hc
  simp only [he,Nat.add_sub_cancel_left] at hr hz hf hc
  by_cases h₂ : entry M 2 (r+L) = 0
  · by_cases h₁ : entry M 1 (r+L) = 0
    · have hrow : TRIO.srow M (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,h₂,h₁];rfl
      rw [hrow] at hr hc
      have h : Horizontal.Weighted.Case M r L := ⟨hs,ht,hp,hr,h₁⟩
      have hpos : 0 < r := by
        by_contra! hh
        have hh' := hX.r0p _ _ hr
        apply hf
        rw [col_eq_entries,hh',h₁,h₂,Nat.eq_zero_of_le_zero hh,hX.e00]
      exact ⟨_,Horizontal.Local.accepted h ha hpos hc⟩
    have hrow : TRIO.srow M (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,h₂];split_ifs <;> omega
    rw [hrow] at hr hc
    have hx := anc0_e0_lt (anc0_of_par M 1 _ _ hr) (by omega)
    have h : Pivot.Case M r L (entry M 0 (r+L) - entry M 0 r) :=
      ⟨hs,ht,hp,by omega,hr,h₂⟩
    exact ⟨_,Pivot.Local.accepted h ha hc⟩
  have hrow : TRIO.srow M (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr hc
  have h : ThirdRow.Case M r L := ⟨hs,ht,hp,hr⟩
  exact ⟨_,ThirdRow.Local.band h ha hc⟩

theorem failed (h : Obstruction D) :
    ∃ k, ∀ n, k ≤ n → ∀ s, audit D.1 n s = false := by
  obtain ⟨k,hk⟩ := obstruction_misses h
  refine ⟨k,fun n hn s => Bool.eq_false_iff.mpr fun ht => ?_⟩
  obtain ⟨j,hj⟩ := passed D.2 h.large ht
  exact hk (n+1) (by omega) j hj

def residual (M : Mat) := M ∈ refined M.length ∧ Fixed.Large M

theorem incomplete_iff : ¬ Complete ↔
    ∃ D, Obstruction D ∧ residual D.1 ∧ ∃ k, ∀ n, k ≤ n → ∀ s, audit D.1 n s = false := by
  rw [obstruction_iff]
  exact ⟨fun ⟨D,h⟩ => ⟨D,h,⟨refined_of h le_rfl,h.large⟩,failed h⟩,
    fun ⟨D,h,_⟩ => ⟨D,h⟩⟩

theorem sufficient
    (h : ∀ M, residual M → ∀ k, ∃ n, k ≤ n ∧ ∃ s, audit M n s = true) : Complete := by
  by_contra he
  obtain ⟨D,_,hm,k,hk⟩ := incomplete_iff.mp he
  obtain ⟨n,hn,s,ht⟩ := h _ hm k
  exact Bool.false_ne_true ((hk n hn s).symm.trans ht)

theorem exact_criterion : Complete ↔
    ∀ M, residual M → ∀ k, ∃ n, k ≤ n ∧ ∃ s,
      audit M n s = true ∨ Peak.witness M (n+1) s = true := by
  constructor
  · intro h M hm k
    obtain ⟨s,hs⟩ := Peak.witnessed.mpr (refined_iff.mp h _ _ hm.1) (k+1)
    exact ⟨k,le_rfl,s,.inr hs⟩
  intro h
  by_contra he
  obtain ⟨D,ob,hm,k,hk⟩ := incomplete_iff.mp he
  obtain ⟨m,hm'⟩ := obstruction_misses ob
  obtain ⟨n,hn,s,ht|ht⟩ := h _ hm (max k m)
  · exact Bool.false_ne_true ((hk n (by omega) s).symm.trans ht)
  simp only [Peak.witness,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨ho,hl⟩,hd⟩,hu⟩ := ht
  have hv := evaluate_val D.2.1 D.2.2
  have hc := (cof_of_lt_Om1 _ ho (val_lt_Om1 hv) ((z_le _).trans_lt hu).ne').resolve_left
    (WfCofH1.hNotSucc _ D.2.1 D.2.2 ob.large.atomic.1 ob.large.last _ hv)
  exact hm' (n+1) (by omega) s ⟨hl,ho,hc,hd,hu.le⟩

#print axioms passed
#print axioms failed
#print axioms sufficient
#print axioms exact_criterion
end Ytosk.Inverse.Vault.Sweep

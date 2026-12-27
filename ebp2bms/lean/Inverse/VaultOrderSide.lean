import Inverse.VaultOrderAlign

/-! # The counted lists off the two boundary columns are unchanged -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

open ThirdRow
namespace Scene
variable (H : Scene M N r L q n)
include H

theorem noBump (i) (hi : par M 0 q = some i) : col M q ≠ bump M i := by
  intro he
  by_cases hh : q = r
  · have hx := H.source.heights.1
    subst q
    have := e2_of_col (show col M r = (entry M 0 i+1,entry M 1 i,1) from he)
    omega
  have hx := (H.source.indirect H.parent hh).1
  rw [hx] at hi;cases hi
  have ht := (Indirect.rows H.source H.parent hh).2.1
  have := e1_of_col (show col M q = (entry M 0 r+1,entry M 1 r,1) from he)
  omega

theorem root : (valuation N).v r = (valuation M).v r := by
  have h := H.source
  have hs := H.std
  obtain ⟨_,hrk⟩ := rk_std hs.1 hs.2
  obtain ⟨_,_,_,_,hd,he⟩ := h.delta
  rw [H.dest,h.step hd he] at hs hrk ⊢
  exact vr_N h.len h.pos h.anc H.parent hd H.reps he h.heights.1 (par1_entry_lt h.one)
    H.noBump h.one h.inv.uat (sInvXJ_std hs.1 hs.2).1.toSInv.uat (consistent h.std.1 h.std.2)
    (consistent hs.1 hs.2) hrk

theorem old (hi : i < r+L) (hr : i ≠ r) (hq : i ≠ q) (hj : j ∈ CL N i) : j ∈ CL M i := by
  have h := H.source
  have hs := H.std
  have hc := cl_mem_children hj
  have ht : Counted N i j := of_decide_eq_true (List.mem_filter.mp hj).2
  refine List.mem_filter.mpr ⟨H.kids hi ▸ hc,decide_eq_true ?_⟩
  obtain ⟨_,_,_,_,ha,hb⟩ := h.delta
  rw [H.dest,h.step ha hb] at hs hc ht
  rcases counted_N2g h.len h.pos h.anc H.parent ha H.reps h.heights.1 (par1_entry_lt h.one)
    h.inv.uat (sInvXJ_std hs.1 hs.2).1.toSInv.uat hi hc ht with hd|hd|⟨hn,_,he⟩
  · exact hd
  · exact (hq hd.1).elim
  exact (hr (Option.some.inj (he.symm.trans (h.indirect H.parent hn).1))).elim

theorem child (hr : i ≠ r) (hq : i ≠ q) (hj : j ∈ children M i) :
    j < r+L ∧ (q ≠ r → j ≠ q) := by
  have hp := (mem_children_iff.mp hj).2
  have := (mem_children hj).2
  have := H.source.len
  constructor
  · by_contra! hn
    rw [show j=r+L by omega,H.parent] at hp
    exact hq (Option.some.inj hp).symm
  intro hn he
  rw [he,(H.source.indirect H.parent hn).1] at hp
  exact hr (Option.some.inj hp).symm

include good in
theorem side (hi : i < r+L) (hr : i ≠ r) (hq : i ≠ q) :
    CL N i = CL M i ∧ CL M i = CL (M.take (r+L)) i := by
  have h := H.source
  have D : Data M (r+L) := ⟨h.std,h.len,good _ (Sibling.take h.std)⟩
  have ht (j) (hj : j ∈ CL M i) : j ∈ CL (M.take (r+L)) i := by
    have hm := cl_mem_children hj
    obtain ⟨hl,he⟩ := H.child hr hq hm
    by_cases hh : j ≠ q
    · exact Indirect.earlier_kept D H.parent hj hl hh
    have hjr : j = r := by by_contra hn;exact hh (he (by grind))
    let P := M.take (r+L)
    have hz : entry P 2 j = 0 := by unfold P;rw [entry_take _ _ hl,hjr,h.heights.1]
    refine List.mem_filter.mpr ⟨by rw [children_take];simp [hm,hl],
      decide_eq_true (show Counted P i j from ⟨?_,?_⟩)⟩
    · intro hb
      have := e2_of_col (show col P j = (entry P 0 i+1,entry P 1 i,1) from hb)
      omega
    rintro ⟨hu,_⟩
    obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hu
    have := upg_target_e2 (show upg P k = some j from of_decide_eq_true hk)
    omega
  have sub (X : Mat) (hs : standard X) (hl : r+L ≤ X.length) (he : X.take (r+L) = M.take (r+L))
      (j) (hj : j ∈ CL (M.take (r+L)) i) : j ∈ CL X i := by
    rw [← he] at hj
    obtain ⟨A,C,hh⟩ := List.mem_iff_append.mp hj
    obtain ⟨R,hR,_⟩ := align good hs hi hl hh
    simp [hR]
  exact ⟨eq_of_sorted_mem _ _ (cl_sorted _ _) (cl_sorted _ _) (fun j =>
    ⟨H.old hi hr hq,fun hj => sub N H.std H.size.le H.common j (ht j hj)⟩),
    eq_of_sorted_mem _ _ (cl_sorted _ _) (cl_sorted _ _) (fun j =>
    ⟨ht j,sub M h.std (by have := h.len;omega) rfl j⟩)⟩

end Scene
#print axioms Scene.side

end Ytosk.Inverse.OrderProof


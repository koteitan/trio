import Inverse.VaultLocalDrop
import Ytosk.V3AT0OBase

/-! # Deleting a last column cannot increase the subscript if its inputs decrease -/
namespace Ytosk.Inverse.Truncation
open T Forest AT0
open Principal (standard)
variable {M : Mat} {i j p : Nat} {ρ τ : Valn} {rk : Bool → Nat → Nat}

structure Data (M : Mat) (p : Nat) (ρ τ : Valn) (rk : Bool → Nat → Nat) : Prop where
  len : p+1 = M.length
  std : standard M
  full : Cons M ρ
  good : Good3 M ρ
  pre : Cons (M.take p) τ
  ord : Rk (M.take p) rk
  ot : ∀ i, i < p → isOT (τ.o i) = true

variable (h : Data M p ρ τ rk)
include h

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem size : (M.take p).length = p := by rw [List.length_take];have := h.len;omega

theorem sub_ot (hi : i < p) : isOT (τ.v i) = true :=
  ot_v_of_o h.pre h.ord (fun j hj => h.ot j (by rwa [size h] at hj)) i (by rwa [size h])

theorem sub_le (hi : i < p)
    (ho : ∀ j, j < p → rk true j < rk false i → τ.o j ≤ ρ.o j)
    (hv : ∀ j, j < p → rk false j < rk false i → τ.v j ≤ ρ.v j) :
    τ.v i ≤ ρ.v i := by
  have I := inv h
  have ht : i < (M.take p).length := by rwa [size h]
  have hm : i < M.length := by have := h.len;omega
  have hp := vOpt_take h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.full h.good h.pre h.ord hi
  have hV := vOpt_ot h.good hm
  have hV' : isOT (vOpt τ (par (M.take p) 1 i)) = true := by rwa [hp]
  by_cases he : entry M 1 i = 0
  · rw [(h.pre _ ht).2,vRhs,entry_take _ _ hi,if_pos he];exact z_le _
  have he' : entry (M.take p) 1 i ≠ 0 := by rwa [entry_take _ _ hi]
  have hs := ((h.ord i ht).2.2 he').2
  by_cases hz : entry M 2 i = 0
  · have hz' : entry (M.take p) 2 i = 0 := by rwa [entry_take _ _ hi]
    cases hu : upg (M.take p) i with
    | none =>
      rw [(h.pre i ht).2,vRhs,if_neg he',if_pos hz',hu,hp]
      obtain ⟨j,hj⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero he)
      obtain ⟨r,hr⟩ := rk_std h.std.1 h.std.2
      change sf (add (vOpt ρ (par M 1 i)) one) ≤ _
      rw [add_one_eq_succ hV,sf_ot (isOT_succ hV),hj]
      exact succ_le_of_lt (v_par1_lt h.full h.good hr _ _ _ le_rfl hm he hj)
    | some j =>
      have hj := upg_lt ht hu
      have hu' := hu
      rw [upg_take M (by have := upg_succ_lt hu;rw [size h] at this;exact this : i+1 < p)] at hu'
      rw [v_upg_eq h.pre ht he' hz' hu hV' (fun _ _ _ e he => h.ot _ (by
        have := (mem_children he).2;rwa [size h] at this)),
        v_upg_eq h.full hm he hz hu' hV (fun _ _ _ e he => h.good.ot_o e (mem_children he).2)]
      exact hv _ (by rwa [size h] at hj) (hs.1 hz' j hu)
  have hz' : entry (M.take p) 2 i ≠ 0 := by rwa [entry_take _ _ hi]
  have hh : ∀ j ∈ children M i, j < p → col M j = bump M i →
      ∀ e ∈ children M j, e < p → τ.o e ≤ ρ.o e := by
    intro j hj hj' hb e he he'
    exact ho e he' (hs.2 hz' j (by rw [children_take];simp [hj,hj'])
      (by rw [col_take M hj',bump_take M hi,hb]) e (by rw [children_take];simp [he,he']))
  obtain ⟨hle,ho',ho₀⟩ := bumpW_prefix_le_full hi hh
    (fun _ _ _ _ e _ he => h.ot e he) (fun _ _ _ e he => h.good.ot_o e (mem_children he).2)
  unfold bumpW at ho' ho₀
  rw [(h.pre i ht).2,(h.full i hm).2,vRhs,vRhs,if_neg he',if_neg he,if_neg hz',if_neg hz,hp,
      sf_ot (isOT_add hV ho'),sf_ot (isOT_add hV ho₀)]
  exact add_le_add_left _ hle

#print axioms sub_le
end Ytosk.Inverse.Truncation

import Inverse.VaultRegularPrefix

/-! # Subscript bounds without the destination child order -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open OrderProof ThirdRow AT0
variable (good : Terms) (H : Scene M N r L q n) (hg : Good3 M (valuation M))
include good H hg

omit good in
theorem levels (hne : q ≠ r) : (valuation N).v q = qnS M (valuation M) r L q ∧
    (valuation N).v q < (valuation M).v q := by
  have h := H.source
  obtain ⟨_,hr⟩ := rk_std h.std.1 h.std.2
  have I := Thin.basic h.std hg hr
  have hn := H.reps
  have b := h.cut hn
  have C := consistent b.std.1 b.std.2
  rw [H.dest]
  have he : (valuation (expand M n)).v q = qnS M (valuation M) r L q := by
    rw [h.gexp] at C ⊢
    exact Thin.Proved.Ytosk.vq_eq_gexp h.std.1 h.std.2 I h.nz h.last_row h.len h.par hn C H.parent hne
  exact ⟨he,he.trans_lt (Thin.Proved.Ytosk.qn_vqlt h.std.1 h.std.2 I h.len h.par H.parent hne)⟩

-- As in Scene.sub, using just Terms for the reads in N.
theorem sub (R : Rk M rk) (hi : i < r+L)
    (hv : ∀ j, j < r+L → rk false j < rk false i → (valuation N).v j ≤ (valuation M).v j)
    (ho : ∀ j, j < r+L → rk true j < rk false i → (q ≠ r → j ≠ q) →
      (valuation N).o j ≤ (valuation M).o j) :
    (valuation N).v i ≤ (valuation M).v i := by
  have hs := H.source.std
  have gn := good _ H.std
  have hm : i < M.length := by have := H.source.len;omega
  have hn := hi.trans H.size
  have C := consistent hs.1 hs.2
  have D := consistent H.std.1 H.std.2
  by_cases hr : i = r
  · rw [hr,H.root]
  by_cases hq : i = q
  · rw [hq]; exact (levels H hg (by grind)).2.le
  have hp : vOpt (valuation N) (par N 1 i) = vOpt (valuation M) (par M 1 i) := by
    have he : par N 1 i = par M 1 i := by rw [← par_take _ 1 _ hi,H.common,par_take _ 1 _ hi]
    rw [he]
    cases hx : par M 1 i with
    | none => rfl
    | some j =>
      change (valuation N).v j = (valuation M).v j
      rw [Thin.Proved.Ytosk.Inverse.OrderProof.keep good H.std hi H.size.le (.inl (he.trans hx)),
        Thin.Proved.Ytosk.Inverse.OrderProof.keep good hs hi (by have := H.source.len;omega) (.inl hx),H.common]
  have hV := vOpt_ot hg hm
  by_cases he : entry M 1 i = 0
  · rw [(D _ hn).2,vRhs,H.row hi,if_pos he];exact z_le _
  have he' : entry N 1 i ≠ 0 := by rwa [H.row hi]
  have hh := ((R i hm).2.2 he).2
  by_cases hz : entry M 2 i = 0
  · have hz' : entry N 2 i = 0 := by rwa [H.row hi]
    cases hu : upg N i with
    | none =>
      rw [(D _ hn).2,vRhs,if_neg he',if_pos hz',hu,hp]
      obtain ⟨j,hj⟩ := par1_exists H.source.inv.e00 H.source.inv.r01 (Nat.pos_of_ne_zero he)
      change sf (add (vOpt (valuation M) (par M 1 i)) one) ≤ _
      rw [add_one_eq_succ hV,sf_ot (isOT_succ hV),hj]
      exact succ_le_of_lt (v_par1_lt C hg R _ i j le_rfl hm he hj)
    | some j =>
      obtain ⟨hj,hu'⟩ := H.subUp hi hu
      rw [v_upg_eq D hn he' hz' hu (Thin.Proved.Ytosk.vOpt_ot gn hn) (fun _ _ _ e ha => gn.ot_o e (mem_children ha).2),
        v_upg_eq C hm he hz hu' hV (fun _ _ _ e ha => hg.ot_o e (mem_children ha).2)]
      exact hv _ hj (hh.1 hz j hu')
  obtain ⟨hle,ho',ho₀⟩ := bumpW_prefix_le_full (N:=M) (τ:=valuation N) (σ:=valuation M) hi
    (fun j hj _ hb e ha hl => ho _ hl (hh.2 hz j hj hb e ha) (H.away hb ha))
    (fun _ _ _ _ e _ he => gn.ot_o e (he.trans H.size))
    (fun _ _ _ e ha => hg.ot_o e (mem_children ha).2)
  rw [← H.weights hi hq] at hle ho'
  unfold bumpW at ho' ho₀
  rw [(D _ hn).2,(C _ hm).2,vRhs,vRhs,H.row hi,H.row hi,if_neg he,if_neg he,if_neg hz,
      if_neg hz,hp,sf_ot (isOT_add hV ho'),sf_ot (isOT_add hV ho₀)]
  exact add_le_add_left _ hle

#print axioms sub


end Ytosk.Inverse.Regularity


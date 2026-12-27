import Inverse.VaultShort

/-! # Evaluation of a horizontal sum with an exceptional final copy -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Short

noncomputable def block (M : Mat) (r L n : Nat) :=
  app (mulT (omid M r L (valuation M)) (index M r L n - 1)) ((valuation (M.take (r+L))).o r)

theorem sum_last {l : List T} (ho : isOT (app (sumN l) (app (mulT y n) x)) = true) :
    sumN (l ++ (List.replicate n y ++ [x])) = app (sumN l) (app (mulT y n) x) := by
  rw [← app_assoc] at ho ⊢
  rw [← List.append_assoc,sumN_snoc,Horizontal.sum (isOT_app_left ho),add_eq_app ho,sf_ot ho]

variable (h : Case M r L)
include h

theorem repeated (hg : Ytosk.par M 0 r = some g) (hc : Counted M g r)

    {l : List T} (ho : isOT (app (sumN l) (block M r L (n+2))) = true) :
    sumN (l ++ ((List.range (n+2)).map (fun i => r+i*L)).map
        (cnt (copies M r L (n+2)) (valuation (copies M r L (n+2))) g)) =
      app (sumN l) (block M r L (n+2)) := by
  let F := cnt (copies M r L (n+2)) (valuation (copies M r L (n+2))) g
  let y := omid M r L (valuation M)
  have hn : 2 ≤ n+2 := by omega
  have hv (k : Nat) (hk : k < n+1) (hskip : k = 0 → skip M r L = false) : F (r+k*L) = y := by
    have hh := h.visible hn hg hc (by omega : k < n+2) hskip
    unfold F
    rw [cnt,if_neg hh.1,if_neg hh.2,h.root hn (by omega : k < n+2),if_pos (by omega : k+1 < n+2)]
  rw [List.map_map,Function.comp_def]
  have he : F (r+(n+1)*L) = (valuation (M.take (r+L))).o r := by
    have hh := h.visible hn hg hc (by omega : n+1 < n+2) (by simp)
    unfold F
    rw [cnt,if_neg hh.1,if_neg hh.2,h.root hn (by omega : n+1 < n+2),if_neg (by omega)]
  unfold F at he
  rw [List.range_succ,List.map_append,List.map_singleton,he]
  unfold block index at ho ⊢
  split
  · rename_i hs
    rw [if_pos hs] at ho
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,Nat.zero_mul,Nat.add_zero r,
      h.hidden hn (Nat.zero_le g |>.trans_lt (par_lt _ _ _ _ hg)) hs]
    have hh (k) (hk : k ∈ List.range n) : F (r+k.succ*L) = y :=
      hv _ (by have := List.mem_range.mp hk;omega) (by simp)
    unfold F at hh
    rw [List.map_congr_left hh,List.map_const',List.length_range]
    change sumN (l ++ ([z] ++ (List.replicate n y ++ [_]))) = _
    rw [← List.append_assoc]
    have hz : sumN (l ++ [z]) = sumN l := by
      rw [sumN_snoc,add_z_right,sf_ot (isOT_app_left ho)]
    rw [← hz] at ho ⊢
    exact sum_last ho
  · rename_i hs
    rw [if_neg hs] at ho
    have hh (k) (hk : k ∈ List.range (n+1)) : F (r+k*L) = y :=
      hv _ (List.mem_range.mp hk) (fun _ => Bool.eq_false_iff.mpr hs)
    unfold F at hh
    rw [List.map_congr_left hh,List.map_const',List.length_range]
    exact sum_last ho

theorem first (ho : isOT ((valuation (M.take (r+L))).o r) = true)
    (hl : Lhd z ((valuation (M.take (r+L))).o r) (omid M r L (valuation M))) :
    Band ((valuation M).o r) (block M r L (n+2)) (index M r L (n+2)-1) := by
  have ht := h.good.ot_o r (by have := h.len;omega)
  have hc : cof ((valuation M).o r) = .omega := by
    have I := h.inv
    obtain ⟨hx,_⟩ := o_r_omid h.len h.pos h.par (by decide : 1 ≤ 2) I.r0p I.z2 I.sibDec
      I.z1c I.uat I.uab h.zero h.e2 le_rfl (consistent h.std.1 h.std.2) h.good
    rw [hx]
    simp [cof,show ∀ t, isSucc (app t one) = true from isSucc_succ,
      show ∀ t, app t one ≠ z from fun _ e => by
      have := (app_eq_z e).2; contradiction]
  unfold Band block
  rw [h.mid,h.mid]
  apply middle ho hl
  rw [← h.mid]
  exact (Normal.omega_ot ht hc _).1

#print axioms repeated
end Short
end Ytosk.Inverse.Horizontal

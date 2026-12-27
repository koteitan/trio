import Inverse.VaultFlatCount
import Ytosk.V3T0F

/-! # Summing the repeated values at the parent of a copied block -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (quiet)

theorem sum {l : List T} (h : isOT (app (sumN l) (mulT x n)) = true) :
    sumN (l ++ List.replicate n x) = app (sumN l) (mulT x n) := by
  induction n with
  | zero => simp [mulT]
  | succ n ih =>
    rw [mulT_succ',← app_assoc] at h ⊢
    have he : List.replicate (n+1) x = List.replicate n x ++ [x] := by
      simpa using (List.replicate_add (a:=x) (n:=1) (m:=n))
    rw [he,← List.append_assoc,sumN_snoc,ih (isOT_app_left h),add_eq_app h,sf_ot h]

def index (M : Mat) (r L n : Nat) : Nat :=
  if skip M r L then n-1 else n

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

theorem mid (n : Nat) :
    fs ((valuation M).o r) (natT n) = mulT (omid M r L (valuation M)) n := by
  have I := h.inv
  obtain ⟨hx,hy⟩ := o_r_omid h.len h.pos h.par (by decide : 1 ≤ 2) I.r0p I.z2 I.sibDec
    I.z1c I.uat I.uab h.zero h.e2 le_rfl (consistent h.std.1 h.std.2) h.good
  rw [hx,hy,fs_succ_arg]

include hn
theorem earlier (hi : i < r) (hj : j < r) :
    Counted (copies M r L n) i j ↔ Counted M i j :=
  counted_lt0 h.len h.pos h.par (by omega) h.inv.r0p h.inv.z2 h.e2 hn hi hj

theorem left {K : List Nat} (ht : fixed M π = true) (hp : π (r+L) = true)
    (hi : i < r) (hs : quiet π K = true) (hl : ∀ j ∈ K, j < r) :
    K.map (cnt (copies M r L n) (valuation (copies M r L n)) i) =
      K.map (cnt M (valuation M) i) := by
  apply List.map_congr_left
  intro j hj
  exact cnt_eq_of (h.earlier hn hi (hl j hj))
    (h.branch hn ht hp (hl j hj) (by simpa using List.all_eq_true.mp hs j hj))

theorem children {K : List Nat} (he : Ytosk.par M 0 r = some g)
    (hc : Ytosk.children M g = K ++ [r]) :
    Ytosk.children (copies M r L n) g = K ++ (List.range n).map (fun i => r+i*L) := by
  rw [copies,children_g0 h.len h.pos h.par (by omega) he,hc]
  cases n with
  | zero => omega
  | succ n =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    simp [Function.comp_def]

theorem repeated (hg : Ytosk.par M 0 r = some g) (hc : Counted M g r)
    (hf : (valuation (M.take (r+L))).o r = omid M r L (valuation M))
    {l : List T} (ho : isOT (app (sumN l) (mulT (omid M r L (valuation M)) (index M r L n))) = true) :
    sumN (l ++ ((List.range n).map (fun i => r+i*L)).map
        (cnt (copies M r L n) (valuation (copies M r L n)) g)) =
      app (sumN l) (mulT (omid M r L (valuation M)) (index M r L n)) := by
  let F := cnt (copies M r L n) (valuation (copies M r L n)) g
  let y := omid M r L (valuation M)
  have hv (k : Nat) (hk : k < n) (hskip : k = 0 → skip M r L = false) : F (r+k*L) = y := by
    have hh := h.visible hn hg hc hk hskip
    unfold F
    rw [cnt,if_neg hh.1,if_neg hh.2,h.root hn hk,hf,ite_self]
  rw [List.map_map,Function.comp_def]
  unfold index at ho ⊢
  split
  · rename_i hs
    rw [if_pos hs] at ho
    have hd : List.range n = 0 :: (List.range (n-1)).map Nat.succ := by
      cases n with
      | zero => omega
      | succ n => exact List.range_succ_eq_map
    rw [hd,List.map_cons,List.map_map,Function.comp_def,Nat.zero_mul,Nat.add_zero,
      h.hidden hn (Nat.zero_le g |>.trans_lt (par_lt _ _ _ _ hg)) hs]
    have hh (k) (hk : k ∈ List.range (n-1)) : F (r+k.succ*L) = y :=
      hv _ (by have := List.mem_range.mp hk;omega) (by simp)
    change sumN (l ++ z :: (List.range (n-1)).map (fun k => F (r+k.succ*L))) = _
    rw [List.map_congr_left hh,List.map_const',List.length_range,
      show z :: List.replicate (n-1) y = [z] ++ List.replicate (n-1) y from rfl,← List.append_assoc]
    have he : sumN (l ++ [z]) = sumN l := by
      rw [sumN_snoc,add_z_right,sf_ot (isOT_app_left ho)]
    rw [Horizontal.sum (l:=l ++ [z]) (x:=y) (n:=n-1) (by rw [he];exact ho),he]
  · rename_i hs
    rw [if_neg hs] at ho
    have hh (k) (hk : k ∈ List.range n) : F (r+k*L) = y :=
      hv _ (List.mem_range.mp hk) (fun _ => Bool.eq_false_iff.mpr hs)
    change sumN (l ++ (List.range n).map (fun k => F (r+k*L))) = _
    rw [List.map_congr_left hh,List.map_const',List.length_range]
    exact Horizontal.sum ho

#print axioms mid
#print axioms repeated
end Case
end Ytosk.Inverse.Horizontal


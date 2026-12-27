import Inverse.VaultCountedLevel

/-! # Original and truncated arguments at a counted copy root -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace CountedRoot
open ALbC

variable {K : List Nat}
variable (h : Case M r L)
include h


theorem sub (hg : Good3 M (valuation M)) :
    (valuation M).v (r+L) = add ((valuation M).v r) (psi z one z) := by
  have hp := par1_entry_lt h.one
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  rw [(hc (r+L) (by omega)).2,vRhs,if_neg (by omega),if_neg (by rw [h.heights.2];decide),
    h.one,children_last hl]
  exact sf_ot (isOT_add (hg.ot_v _ (Local.source h).size) (by rfl))

theorem original (hg : Good3 M (valuation M))
    {K : List Nat} (hCLM : CL M r = K ++ [r + L]) :
    (∀ q ∈ summands (t2B ((valuation M).v r) (valuation M) K), psi ((valuation M).v (r + L)) z z ≤ q) ∧ isOT (t2B ((valuation M).v r) (valuation M) K) = true ∧
      (valuation M).o r = psi ((valuation M).v r) (app (t2B ((valuation M).v r) (valuation M) K) (psi ((valuation M).v (r + L)) z z)) z := by
  have hlen := h.len
  have hrx := par_lt _ _ _ _ h.par
  have hc := consistent h.std.1 h.std.2
  have hrM : r < M.length := by omega
  have hxM : r + L < M.length := by omega
  have hVot : isOT ((valuation M).v r) = true := hg.ot_v r hrM
  obtain ⟨hsM, hpM⟩ := cl_vals hc hg hrM
  have hsM' := hsM
  have hpM' := hpM
  rw [hCLM] at hsM hpM
  simp only [List.map_append, List.map_singleton] at hsM hpM
  have hoxM : (valuation M).o (r + L) = psi ((valuation M).v (r + L)) z z := by
    rw [o_cl_eq hc hg hxM]
    have : CL M (r + L) = [] := by
      unfold CL; rw [children_last_nil hlen]; rfl
    rw [this]; rfl
  have hLs := sumN_dec (K.map (valuation M).o) (fun t ht => hsM t (List.mem_append_left _ ht))
    (List.pairwise_append.mp hpM).1
  have hBc : ∀ q ∈ summands (t2B ((valuation M).v r) (valuation M) K), psi ((valuation M).v (r + L)) z z ≤ q := by
    apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN (K.map (valuation M).o)) z hLs.1
    · rw [hLs.2]; intro q hq; rw [← hoxM]
      exact (List.pairwise_append.mp hpM).2.2 q hq _ (by simp)
    · simp [summands]
  have hBot : isOT (t2B ((valuation M).v r) (valuation M) K) = true :=
    isOT_spArg _ _ _ rfl hLs.1
  refine ⟨hBc,hBot,?_⟩
  rw [o_last_form hc hrM hVot hCLM (fun c h' => hsM' _ (List.mem_map_of_mem h')) hpM' hoxM]
  congr 1
  apply step_app_leaf hBot (T.not_lt_z _)
  exact fun hne => hBc _ (last_mem_summands hne)

theorem initial (hg : Good3 M (valuation M)) (ht : Truncation.Outputs (M.take (r+L)))
    (hk : CL M r = K ++ [r+L])
    (hf : sh ((valuation M).v r) (succ ((valuation M).v r)) (t2B ((valuation M).v r) (valuation M) K) =
      t2B ((valuation M).v r) (valuation M) K) :
    let V := (valuation M).v r
    let τ := valuation (M.take (r+L))
    let W := t2W1 (M.take (r+L)) V τ r
    isOT (psi (succ V) W z) = true ∧ W ≤ t2B V (valuation M) K := by
  have hs := Sibling.take (i:=r+L) h.std
  have hl := h.len
  have hi := par_lt _ _ _ _ h.par
  obtain ⟨rk,hrk⟩ := rk_std hs.1 hs.2
  let τ := valuation (M.take (r+L))
  let V := (valuation M).v r
  have hd : Truncation.Data M (r+L) (valuation M) τ rk :=
    ⟨hl,h.std,consistent h.std.1 h.std.2,hg,consistent hs.1 hs.2,hrk,
      fun i hi => ht i (by rw [lenT hl];exact hi)⟩
  have hV := hg.ot_v r (Local.source h).size
  have hr : r < (M.take (r+L)).length := by rw [lenT hl];exact hi
  have he := o_cl_eq hd.pre (Truncation.good hd) hr
  have ho := ht r hr
  change isOT (τ.o r) = true at ho
  rw [he] at ho
  have hv := lt_of_le_of_lt (Truncation.monotone hd hi).2 (lt_succ_self V)
  have hh := isOT_shTop (Truncation.sub_ot hd hi) (isOT_succ hV) hv ho le_rfl
  rw [shf_self] at hh
  refine ⟨hh,?_⟩
  obtain hz|heq := Truncation.bare hd hi he (o_cl_eq hd.full hg (Local.source h).size)
  · unfold t2W1
    rw [hz,sh_z];exact z_le _
  have hb := (original h hg hk).2.1
  have hle := Truncation.before_last hd hi hk
  unfold t2W1
  rw [heq]
  rw [heq] at ho hle
  have hu := sh_le_sh hV (isOT_succ hV) (lt_succ_self _).le (isOT_arg ho) hb hle
  rwa [hf] at hu

#print axioms original
#print axioms initial
end CountedRoot
end Ytosk.Inverse.ThirdRow

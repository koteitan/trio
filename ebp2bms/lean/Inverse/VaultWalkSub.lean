import Inverse.VaultWalkZero

/-! # Growth of subscripts before any possible failure of regularity -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h

theorem grow_sub (hd : d < p) (hl : rk false d < rk true i)
    (ho : ∀ j, j < p → rk true j < rk false d → (valuation (M.take p)).o j ≤ (valuation M).o j)
    (hv : ∀ j, j < p → rk false j < rk false d → (valuation (M.take p)).v j ≤ (valuation M).v j) :
    (valuation (M.take p)).v d ≤ (valuation M).v d := by
  have I := H.inv
  have hs := Sibling.take (i:=p) H.std
  have hc := consistent hs.1 hs.2
  have ht : d < (M.take p).length := by rwa [lenT H.len]
  have hm : d < M.length := by have := H.len;omega
  have hp : vOpt (valuation (M.take p)) (par (M.take p) 1 d) = vOpt (valuation M) (par M 1 d) := by
    rw [par_take M 1 _ hd]
    cases he : par M 1 d with
    | none => rfl
    | some m =>
      have hmd := par_lt _ _ _ _ he
      exact ((H.agree (hmd.trans hd)).2 (fun hh =>
        ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hh).1 rfl
          (hmd.trans hd)).2.2 d hd he)).symm
  have hV := opt h hm hl
  by_cases he : entry M 1 d = 0
  · rw [(hc _ ht).2,vRhs,entry_take _ _ hd,if_pos he];exact z_le _
  have he' : entry (M.take p) 1 d ≠ 0 := by rwa [entry_take _ _ hd]
  have hh := ((h.rank d hm).2.2 he).2
  by_cases hz : entry M 2 d = 0
  · have hz' : entry (M.take p) 2 d = 0 := by rwa [entry_take _ _ hd]
    cases hu : upg (M.take p) d with
    | none =>
      rw [(hc d ht).2,vRhs,if_neg he',if_pos hz',hu,hp]
      obtain ⟨j,hj⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero he)
      change sf (add (vOpt (valuation M) (par M 1 d)) one) ≤ _
      rw [add_one_eq_succ hV,sf_ot (isOT_succ hV),hj]
      exact succ_le_of_lt (h.higher _ d j le_rfl hl hm he hj)
    | some j =>
      have hj := upg_lt ht hu
      have hu' := (upg_of_take hu).2
      rw [v_upg_eq hc ht he' hz' hu (vOpt_ot H.pre ht)
        (fun _ _ _ e he => H.pre.ot_o e (mem_children he).2),upgraded h hm hl he hz hu']
      exact hv _ (by rwa [lenT H.len] at hj) (hh.1 hz j hu')
  have hz' : entry (M.take p) 2 d ≠ 0 := by rwa [entry_take _ _ hd]
  have hm' (j) (hj : j ∈ children M d) (hb : col M j = bump M d) (k)
      (hk : k ∈ children M j) : rk true k < rk false d := hh.2 hz j hj hb k hk
  obtain ⟨hle,ho',ho₀⟩ := bumpW_prefix_le_full (N:=M) (τ:=(valuation (M.take p))) (σ:=(valuation M)) hd
    (fun j hj _ hb k hk hk' => ho k hk' (hm' j hj hb k hk))
    (fun _ _ _ _ e _ he => H.pre.ot_o e (by rwa [lenT H.len]))
    (fun j hj hb e he => h.out e (mem_children he).2 ((hm' j hj hb e he).trans hl))
  unfold bumpW at ho' ho₀
  rw [(hc d ht).2,(h.cons d hm).2,vRhs,vRhs,if_neg he',if_neg he,if_neg hz',if_neg hz,hp,
      sf_ot (isOT_add hV ho'),sf_ot (isOT_add hV ho₀)]
  exact add_le_add_left _ hle

#print axioms grow_sub
end Walk
end Ytosk.Inverse.Extension

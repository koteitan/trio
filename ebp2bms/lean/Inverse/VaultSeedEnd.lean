import Inverse.VaultSeedLower

/-! # Evaluate a final forward upgrade in either matrix -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

theorem tip (hs : standard M) (hg : Good3 M (valuation M)) (ht : Twins M (valuation M))
    (hd : d ∈ children M r) (he : d < e) (hj : e+1 ∈ children M r)
    (hu : upg M e = some (e+1)) :
    topped M e = true ∧ (valuation M).v e = (valuation M).v (e+1) ∧
    (valuation M).v e ≤ (valuation M).v d := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hm := lt_trans (Nat.lt_succ_self e) (mem_children hj).2
  have hn : children M e = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have := leaf_of_upg_next X.r0p hu k (anc0_of_child hk)
    have := (mem_children hk).1
    omega
  have h₂ : entry M 2 e = 0 := by have := (upg_e12 hu).2;have := X.z2 e;omega
  have hv := v_upg_eq (consistent hs.1 hs.2) hm (upg_e12 hu).1 h₂ hu (vOpt_ot hg hm)
    (fun _ _ _ _ hk => hg.ot_o _ (mem_children hk).2)
  obtain ⟨_,hj₂,hp⟩ := Extension.Walk.root X.toSInv hj (by simpa using hu)
  exact ⟨by rw [topped,hn];rfl,hv,hv.le.trans (twins_le X ht hd hj
    (Nat.lt_succ_of_le he.le) (par1_entry_lt hp) hj₂)⟩

theorem Fork.kid (h : Fork M P p r q) (hd : d ∈ children M i) (hl : d ≤ q) :
    d ∈ children P i := by
  have hh := hl.trans_lt (par_lt _ _ _ _ h.parL)
  have hm : d ∈ children (M.take p) i := by rw [children_take];simp [hd,hh]
  rw [← h.common,children_take] at hm
  exact (List.mem_filter.mp hm).1

theorem Fork.tip (h : Fork M P p r q) (hg : Good3 M (valuation M)) (gg : Good3 P (valuation P))
    (ht : Matching) (hd : d ∈ children M r) (he : d < e) (hj : e+1 ∈ children M r)
    (hu : upg M e = some (e+1)) (hl : e < q)
    {V G : T} (hmq : (valuation M).v q = target V G)
    (hnq : (valuation P).v q = level V G) (hv : V < level V G) (hb : level V G < target V G)
    (hc : e+1 = q ∨ Chain M r q (e+1)) :
    topped M e = true ∧ (valuation M).v e ≤ (valuation M).v d ∧
    topped P e = true ∧ (valuation P).v e ≤ (valuation P).v d ∧
    Route V G (psi ((valuation M).v e) z z) (psi ((valuation P).v e) z z) := by
  have hq := par_lt _ _ _ _ h.parL
  have hu' : upg P e = some (e+1) := by
    rw [← upg_take P (by omega : e+1 < p),h.common,upg_take M (by omega),hu]
  have hj' := h.kid hj hl
  obtain ⟨ha,hv₁,hh⟩ := Indirect.tip h.left.std hg (ht _ h.left.std) hd he hj hu
  obtain ⟨ha',hv₂,hh'⟩ := Indirect.tip h.right.std gg (ht _ h.right.std)
    (h.kid hd (he.trans hl).le) he hj' hu'
  refine ⟨ha,hh,ha',hh',?_⟩
  rw [hv₁,hv₂]
  have hy := gg.ot_v _ (mem_children hj').2
  rcases hc with hc|hc
  · rw [hc,hmq,hnq]
    rw [hc,hnq] at hy
    exact .leaf hy hv hb
  obtain ⟨_,hr,hh,_⟩ := hc.tables h.left.std h.right.std hg gg h.common hq hmq hnq hv hb
  exact .index hy hh hr

theorem Fork.routeTip (h : Fork M P p r q) (hg : Good3 M (valuation M)) (gg : Good3 P (valuation P))
    (hj : e+1 ∈ children M r)
    (hu : upg M e = some (e+1)) (hl : e < q)
    {V G : T} (hmq : (valuation M).v q = target V G)
    (hnq : (valuation P).v q = level V G) (hv : V < level V G) (hb : level V G < target V G)
    (hc : e+1 = q ∨ Chain M r q (e+1)) :
    Route V G (psi ((valuation M).v e) z z) (psi ((valuation P).v e) z z) := by
  have hq := par_lt _ _ _ _ h.parL
  have hu' : upg P e = some (e+1) := by
    rw [← upg_take P (by omega : e+1 < p),h.common,upg_take M (by omega),hu]
  have hj' := h.kid hj hl
  have eq {N : Mat} (hs : standard N) (hg : Good3 N (valuation N)) (hj : e+1 ∈ children N r)
      (hu : upg N e = some (e+1)) : (valuation N).v e = (valuation N).v (e+1) := by
    have hm := lt_trans (Nat.lt_succ_self e) (mem_children hj).2
    have h₂ : entry N 2 e = 0 := by
      have := (upg_e12 hu).2;have := (sInvXJ_std hs.1 hs.2).1.z2 e;omega
    exact v_upg_eq (consistent hs.1 hs.2) hm (upg_e12 hu).1 h₂ hu (vOpt_ot hg hm)
      (fun _ _ _ _ hk => hg.ot_o _ (mem_children hk).2)
  rw [eq h.left.std hg hj hu,eq h.right.std gg hj' hu']
  have hy := gg.ot_v _ (mem_children hj').2
  rcases hc with hc|hc
  · rw [hc,hmq,hnq]
    rw [hc,hnq] at hy
    exact .leaf hy hv hb
  obtain ⟨_,hr,hh,_⟩ := hc.tables h.left.std h.right.std hg gg h.common hq hmq hnq hv hb
  exact .index hy hh hr

#print axioms Fork.tip
#print axioms Fork.routeTip

end Indirect
end Ytosk.Inverse.ThirdRow


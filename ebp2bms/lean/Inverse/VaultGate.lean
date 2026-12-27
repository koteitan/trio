import Inverse.VaultMiddleBounds

/-! # Row two reduces to uncounted upgraded children -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Gate
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M))
  (hn : ∀ n, Good3 (expand M (n+1)) (valuation (expand M (n+1))))
include h


include hg hn in
theorem direct (hp' : par M 0 (r+L) = some r) (k : Nat) :
    Local.Comparison M r k 0 := by
  by_cases hu : upg M (r+L-1) = some (r+L)
  · exact Upgrade.comparison h hp' hu hn hg k
  have hx (i) : upg M i ≠ some (r+L) := by
    intro he
    rw [ALbU.upg_into_last h.len he] at he
    exact hu he
  exact CountedRoot.comparison h hg hp' hx (fun n => hn (n+1))
    (by rw [← h.one_step];exact (hn 0).ot_o) k

include hp hne

theorem last_child : ∀ d ∈ children M r, d ≤ q := by
  intro d hd
  have hpd := (mem_children_iff.mp hd).2
  have hl := h.len
  have hdm := (mem_children hd).2
  have hdx : d ≠ r+L := by
    intro he;rw [he,hp] at hpd;exact hne (Option.some.inj hpd)
  by_contra! hh
  have ha := anc_between (anc0_of_par M 0 _ _ hp) d hh.le (by omega)
  have := (anc0_par ha hh.ne hpd).le
  have := par_lt _ _ _ _ (h.indirect hp hne).1
  omega

omit hp hne in
theorem uncounted {d : Nat} (hd : d ∈ children M r) (hnd : ¬ Counted M r d) :
    topped M d = true ∧ upg M (d-1) = some d := by
  have he := e1_child_r h.len h.inv.r0p h.inv.sibDec h.one hd
  have hb : col M d ≠ bump M r := by
    intro he'
    have := e1_of_col (show col M d = (entry M 0 r+1,entry M 1 r,1) from he')
    omega
  have hh : isUpg M d = true ∧ topped M d = true := by
    by_contra hu;exact hnd ⟨hb,hu⟩
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hh.1
  have hu : upg M i = some d := of_decide_eq_true hi
  have hdi : d = i+1 := by
    by_contra hn
    have := h.inv.uat i d hu hn
    rw [hh.2] at this;contradiction
  rw [show d-1=i by omega]
  exact ⟨hh.2,hu⟩

def Missing (M : Mat) (r L q : Nat) : Prop :=
  (upg M (q-1) = some q ∧ ¬ Counted M r q) ∨
    ∃ K, CL M r = K ++ [q] ∧ ¬ Middle.Stable M (valuation M) r L q K ∧
      ¬ UpgSibV M (valuation M) ∧ ∃ d ∈ children M r, d < q ∧
        ¬ Counted M r d ∧ upg M (d-1) = some d ∧
          ¬ qnS M (valuation M) r L q < (valuation M).v d

include hg hn in
theorem missing (ho : Vault.Sweep.OpenRoot M r) : Missing M r L q := by
  have hm := h.len
  have hl := par_lt _ _ _ _ hp
  have hq : q ∈ children M r := mem_children_iff.mpr ⟨by omega,(h.indirect hp hne).1⟩
  by_cases hc : Counted M r q
  · right
    have hq' : q ∈ CL M r := List.mem_filter.mpr ⟨hq,decide_eq_true hc⟩
    have hk := split_last_max _ _ (cl_sorted M r) hq' (fun _ hd =>
      last_child h hp hne _ (cl_mem_children hd))
    obtain ⟨rk,hI,hC⟩ := h.setup hg hn
    have hf : ¬ Middle.Stable M (valuation M) r L q ((CL M r).filter (fun d => decide (d < q))) := by
      intro hs
      obtain ⟨k,hk'⟩ := ho
      have hb := Middle.bounds h hp hne hk hI hC hs hn (k+1)
      apply hk' k le_rfl 0
      unfold Local.Comparison
      rw [Nat.zero_add]
      exact ⟨hb.1.le,hb.2.le⟩
    have hu : ¬ QNUncRes M (valuation M) r L q := fun hw =>
      hf (Thin.Proved.Ytosk.qn_sigmaB h.std.1 h.std.2 hI hm h.par hp hne hk hw)
    refine ⟨_,hk,hf,fun hs => hu (Thin.Proved.Ytosk.qnUncRes_of_sibV h.std.1 h.std.2 hI hm
      h.par hp hne hk hs),?_⟩
    unfold QNUncRes at hu
    push Not at hu
    obtain ⟨d,hd,hdq,hc',hw⟩ := hu
    exact ⟨d,hd,hdq,hc',(uncounted h hd hc').2,not_lt_of_ge hw⟩
  exact .inl ⟨(uncounted h hq hc).2,hc⟩

#print axioms direct
#print axioms missing
end Gate
end Ytosk.Inverse.ThirdRow

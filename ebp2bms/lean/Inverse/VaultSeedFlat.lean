import Inverse.VaultSeedLow

/-! # The final counted grandchild has the same first-row parent -/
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

structure Flat (M : Mat) (r q d e : Nat) extends Front M r q d where
  tail : ∃ C, CL M d = C ++ [e]
  walk : ColPath M (true,e) (false,q)
  parent : par M 1 e = some r
  zero : entry M 2 e = 0
  next : e < q

theorem Front.flat (hf : Front M r q d) (hs : standard M) (hg : Good3 M (valuation M))
    (hq : q ∈ children M r) (hu : upg M (q-1) = some q) (he : CL M d ≠ []) :
    ∃ e, Flat M r q d e := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨hi,h₂,h₁⟩ := Extension.Walk.root X.toSInv hq hu
  have hd := cl_mem_children hf.mem
  have hm := (mem_children hq).1.trans (mem_children hq).2
  have H : Ready M (valuation M) rk r :=
    ⟨consistent hs.1 hs.2,hr,hm,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩
  have hguard : Guard M r q := ⟨anc0_of_child hq,le1_par1_up ⟨hm,hm,.refl⟩ h₁ (mem_children hq).2⟩
  rcases hf.path.cases_head with h|⟨f,hs',hp⟩
  · cases h
  have hl := decreases hr hs'
  cases hs' with
  | uncounted _ h => contradiction
  | @counted _ e C _ hcl =>
    have hc : e ∈ CL M d := by simp [hcl]
    have hem := cl_mem_children hc
    have hmd := (mem_children hd).1
    have hde := (mem_children hem).1
    have hl' := (hr r hm).2.1 d hd (of_decide_eq_true (List.mem_filter.mp hf.mem).2).1
      (of_decide_eq_true (List.mem_filter.mp hf.mem).2).2
    have hh := end_guard H X.toSInv hi hp (hl.trans hl') hguard
    have hl₁ : entry M 1 r < entry M 1 e := hh.rise (by change e ≠ r;omega)
    have he₁ := X.toSInv.z1c d e hf.two hem
    have := hf.one
    have he₂ : entry M 2 e = 0 := by
      by_contra h
      have := row_two hs hc h;omega
    have hp' := par1_same_of_eq (mem_children hem).2 (mem_children_iff.mp hem).2
      (by omega : entry M 1 e = entry M 1 d) (par1_of_child (mem_children_iff.mp hd).2 (by omega))
    refine ⟨e,hf,⟨C,hcl⟩,hp,hp',he₂,?_⟩
    by_contra! hn
    have hh' := anc_between (anc0_of_child hem) q hf.before.le hn
    exact hmd.not_ge (anc0_par hh' hf.before.ne (mem_children_iff.mp hq).2).le

#print axioms Front.flat

end Indirect
end Ytosk.Inverse.ThirdRow


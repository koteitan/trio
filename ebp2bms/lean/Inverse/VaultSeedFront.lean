import Inverse.VaultSeedFollow

/-! # Read the last counted child and the path to an uncounted upgrade -/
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

structure Front (M : Mat) (r q d : Nat) : Prop where
  last : ∃ A, CL M r = A ++ [d]
  before : d < q
  path : ColPath M (true,d) (false,q)
  one : entry M 1 d = entry M 1 r + 1
  two : entry M 2 d = 1

theorem Front.mem (hf : Front M r q d) : d ∈ CL M r := by
  obtain ⟨A,ha⟩ := hf.last
  simp [ha]

theorem front (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
    (hnc : ¬ Counted M r q) : ∃ d, Front M r q d := by
  have X := (sInvXJ_std h.std.1 h.std.2).1
  obtain ⟨hq,h₁,h₂,_⟩ := rows h hp hne
  have hu := (Gate.uncounted h hq hnc).2
  obtain ⟨d,hd,hdq,hmax,hh⟩ := previous X hq hu
  have hcol := t_child_col X (mem_children_iff.mp hq).2 (mem_children hq).2 h₂ h₁
    (cl_mem_children hd) hdq.le
  rw [t_col_x X (mem_children_iff.mp hq).2 (mem_children hq).2 h₂ h₁] at hcol
  refine ⟨d,?_,hdq,hh,e1_of_col hcol,e2_of_col hcol⟩
  exact c1_last_list (cl_sorted _ _) hd (fun e he => hmax _ he
    (lt_of_le_of_ne (Gate.last_child h hp hne _ (cl_mem_children he))
      (by rintro rfl;exact hnc (of_decide_eq_true (List.mem_filter.mp he).2))))

theorem Front.linked (hf : Front M r q d) (hs : standard M) (hg : Good3 M (valuation M))
    (hq : q ∈ children M r) (hu : upg M (q-1) = some q) (he : CL M d = []) :
    Linked M r q := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨hi,h₂,h₁⟩ := Extension.Walk.root X.toSInv hq hu
  have hd := cl_mem_children hf.mem
  have hm := (mem_children hq).1.trans (mem_children hq).2
  have H : Ready M (valuation M) rk r :=
    ⟨consistent hs.1 hs.2,hr,hm,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩
  have hguard : Guard M r q := ⟨anc0_of_child hq,le1_par1_up ⟨hm,hm,.refl⟩ h₁ (mem_children hq).2⟩
  obtain ⟨A,hA⟩ := hf.last
  exact ⟨A,d,hA,(follow H X hi hguard h₂ hd hf.one hf.two (H.child hf.mem).1
    (skip he hf.path)).resolve_left hf.before.ne⟩

#print axioms front
#print axioms Front.linked

end Indirect
end Ytosk.Inverse.ThirdRow


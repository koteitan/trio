import Inverse.VaultSeedCarry

/-! # Descend the last counted branch until the row-one height increases -/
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

structure Lane (M : Mat) (r q d i : Nat) extends Front M r q d where
  branch : Extension.Walk.Branch M r d i
  level : entry M 1 i = entry M 1 d
  walk : ColPath M (true,i) (false,q)
  next : i < q

theorem Front.lane (hf : Front M r q d) : Lane M r q d d :=
  ⟨hf,branch_start (cl_mem_children hf.mem) (by have := hf.one;omega),rfl,hf.path,hf.before⟩

theorem Lane.rise (hf : Lane M r q d i) : entry M 1 r < entry M 1 i := by
  rw [hf.level,hf.one];omega

theorem Lane.par (hf : Lane M r q d i) : par M 1 i = some r := by
  have hri := (mem_children (cl_mem_children hf.mem)).1.trans_le hf.branch.under.le
  obtain ⟨m,hm,hg⟩ := le1_par1_down hf.branch.guard.2 hri.ne'
  by_cases he : m = r
  · rwa [he] at hm
  have := Guard.rise ⟨row_one hg,hg⟩ he
  have := par1_entry_lt hm
  have := hf.one;have := hf.level;omega

theorem Lane.small (hf : Lane M r q d i) (hq : q ∈ children M r) (hj : j ∈ children M i) : j < q := by
  have ha := hf.branch.under.trans (anc0_of_child hj)
  by_contra! hn
  have hh := anc_between ha q hf.before.le hn
  exact (mem_children (cl_mem_children hf.mem)).1.not_ge
    (anc0_par hh hf.before.ne (mem_children_iff.mp hq).2).le

def Ascent (M : Mat) (r q d : Nat) :=
  ∃ i j C, Lane M r q d i ∧ CL M i = C ++ [j] ∧ entry M 1 d < entry M 1 j

theorem Lane.descend (hf : Lane M r q d i)
    (H : Ready M ρ rk r) (X : SInvX M) (hi : entry M 2 r = 0)
    (hq : q ∈ children M r) (hg : Guard M r q) (hl : rk true i < rk true r)
    (ha : ¬ Ascent M r q d) (hn : CL M i ≠ []) :
    ∃ j C, CL M i = C ++ [j] ∧ Lane M r q d j ∧ rk true j < rk true i := by
  rcases hf.walk.cases_head with he|⟨c,hc,hp⟩
  · cases he
  have hr := decreases H.rank hc
  cases hc with
  | uncounted => contradiction
  | @counted _ j C _ hcl =>
    have hj : j ∈ CL M i := by simp [hcl]
    have hm := cl_mem_children hj
    have hri := (mem_children (cl_mem_children hf.mem)).1.trans_le hf.branch.under.le
    have hh := end_guard H X.toSInv hi hp (hr.trans hl) hg
    have hj₁ : entry M 1 r < entry M 1 j := hh.rise (hri.trans (mem_children hm).1).ne'
    have hjd : entry M 1 j ≤ entry M 1 d := le_of_not_gt fun h => ha ⟨i,j,C,hf,hcl,h⟩
    have hc : i = d → col M j ≠ bump M d := by
      rintro rfl;exact (of_decide_eq_true (List.mem_filter.mp hj).2).1
    exact ⟨j,C,hcl,⟨hf.toFront,hf.branch.child hm hc hj₁,by have := hf.one;omega,hp,
      hf.small hq hm⟩,hr⟩

#print axioms Lane.descend

end Indirect
end Ytosk.Inverse.ThirdRow


import Inverse.VaultReturnInnerExit

/-! # The source of a visit cannot lower the term at a matched exit -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem ExitPoint.take (f : ExitPoint M i c u) (hl : u < b) :
    ExitPoint (M.take b) i c u := by
  have := f.path.le
  refine ⟨?_,anc0_to_take f.path hl,by rw [par_take _ _ _ hl];exact f.par,
    by rw [entry_take _ _ hl];exact f.bot⟩
  rw [children_take,List.mem_filter];exact ⟨f.child,decide_eq_true (by omega)⟩

theorem ExitPoint.copy (hs : standard M) (f : ExitPoint M x (x+m) (x+u))
    (same : HeartMatch M x i r t) (old : u < t) (xl : x+u < M.length) (il : i+t ≤ M.length) :
    ExitPoint M i (i+m) (i+u) := by
  have := f.path.le
  have gd := le1_par1_up (le1_self (by omega)) f.par xl
  have eq := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s f.par
  have mid := same.middle old
  rw [if_pos gd] at mid
  have := same.base (by omega) (by omega)
  have ch : i+m ∈ children M i := by
    have v : HeartMatch M x i r (u+1) := fun _ hu => same _ (by omega)
    exact (v.child_iff hs (by omega) (by omega) (by omega : m < u+1)).mp f.child
  exact ⟨ch,(same.ancestor old.le (by omega : m ≤ u) (same.depth old)).mp f.path,
    par_of_window hs (by omega) ((same.guarded old xl (by omega)).mp gd) (by omega),
    (e2_of_col (same _ old)).trans f.bot⟩

theorem ExitPoint.rank (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (f : ExitPoint M i c u) (hl : u < M.length) (hc : c ∈ CL M i) :
    rk false u < rk true i := by
  have pt := f.take (Nat.lt_succ_self u)
  have ex : BranchExit (M.take (u+1)) i c u := ⟨pt.child,pt.path,pt.par,pt.bot,
    by rw [List.length_take];omega,.inl (by rw [List.length_take];omega)⟩
  have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp hc).2
  have hi := (mem_children f.child).1.trans (mem_children f.child).2
  exact (path_rank (prefix_rk hs hv hr hl) (ex.calls (Sibling.take hs))).trans_lt
    ((hr _ hi).2.1 _ f.child cnt.1 cnt.2)

variable {A : List Nat} {B R : List T}

set_option maxHeartbeats 1000000 in
theorem Visit.exit_conflict (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q B P w)
    (f : ExitPoint M x (x+m) (x+u)) (zero : entry M 2 x = 0)
    (br : HighBranch M x (b-1)) (len : x+u+1 < b) (bl : b < M.length)
    (total : kids (M.take b) x = (P ++ [w]) ++ R)
    (eq : CL (M.take (x+u)) x = A ++ [x+m]) (le : A.length ≤ P.length)
    (lt : (valuation M).v a < (valuation (M.take b)).v (x+m))
    (low : (valuation (M.take b)).v (x+u) ≤ (valuation M).v a)
    (map : BranchStep M x i (u+1) ((valuation (M.take b)).v x) ((valuation M).v i))
    (same : HeartMatch M x i r t) (old : u < t) (il : i+t ≤ M.length)
    (room : i+u+1 < M.length)
    (mid : entry M 1 (i+m) = entry M 1 i + 1) (top : entry M 2 (i+m) = 1)
    (mono : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (seen : CL (M.take (x+u)) (x+m) ≠ [])
    (sub : (valuation (M.take b)).v (x+m) ≤ (valuation (M.take (i+u))).v (i+m))
    (row : ∃ D, CL (M.take (i+u)) i = D ++ [i+m] ∧ D.length = A.length) : False := by
  obtain ⟨dl,term⟩ := f.target H hv ht zero br len bl low lt total (step.tall w (by simp)).2.above eq le
  obtain ⟨D,ed,dd⟩ := row
  have := f.path.le
  have := (mem_children f.child).1
  have := step.size
  have := H.len
  have mu := (mem_children (cl_mem_children (show x+m ∈ CL (M.take (x+u)) x by simp [eq]))).2
  rw [List.length_take] at mu
  obtain ⟨J,ej,_⟩ := extend H.std hv (by omega : i+u ≤ M.length) ed
  have mem : i+m ∈ CL M i := by simp [ej]
  have rc := rank_at_child h mem
  have sm := rc.trans hr
  have gt := (lt.trans_le sub).trans_le ((prior_v_le H.std hv (by omega : i+m < i+u)
    (by omega : i+u ≤ p) (by omega)).trans ((grow H h hh (by omega : i+m < p)).2
      ((h.rank _ (by omega)).1.trans sm)))
  have early := lt_of_le_of_ne (step.after h hh hr ej (dd.trans dl).le)
    (by intro e;rw [e,step.value] at gt;exact lt_irrefl _ gt)
  have other := f.copy H.std same old (by omega) il
  have ceiling := step.exit_floor H hv ht h hh prev hr other mid top (by omega)
    (other.rank H.std hv h.rank (by omega) mem) early gt
  obtain ⟨ch,jump⟩ := f.exit H.std hv zero br len bl (low.trans_lt lt)
  have pt := f.take (by omega : x+u < b)
  have exit : BranchExit (M.take b) x (x+m) (x+u) := by
    refine ⟨pt.child,pt.path,pt.par,pt.bot,by rw [List.length_take];omega,.inr ⟨?_,?_⟩⟩
    · rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true len⟩
    rwa [upg_take M len]
  obtain ⟨z',T',drop,strict,_⟩ := step.drop
  rw [Divergence.kids,ej,List.map_append,List.map_cons] at drop
  have bad := (prefix_slot drop (by rw [List.length_map,dd,dl])).2.trans_lt (strict.trans_eq term)
  apply bad.not_ge
  have hi : i < M.length := by omega
  apply exit_compare H hv h hh exit bl br zero map (r:=r) (u:=u+1)
    (fun _ he => same _ (by omega)) (by omega) (by omega) (by omega)
    (h.sub _ hi ((h.rank _ hi).1.trans hr)) mono ab (step.ge.trans_lt lt) _ (low.trans ceiling) sm
  obtain ⟨S,es⟩ := short_cl H.std hv (by omega : x+u ≤ b) bl.le (x+m)
  rw [es];simp [seen]


#print axioms Visit.exit_conflict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

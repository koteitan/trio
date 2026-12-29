import Inverse.VaultReturnRaised

/-! # A final successor child forces a return at the parent's level

If the right tail is pointwise below the last left child, it can
only cross that step by an argument at the parent's own subscript.
Such an argument comes from a nonempty child at the same level.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Echo (M : Mat) (d j t s k : Nat) : Prop where
  child : k ∈ CL M (j+s)
  same : entry M 1 k = entry M 1 (j+s)
  zero : entry M 2 k = 0
  index : (valuation M).v k = (valuation M).v (j+s)
  branch : CL M k ≠ []
  reaches : (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o k

theorem Stage.echo (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (hk : k ∈ CL M (j+s))
    (eq : (valuation M).v k = (valuation M).v (j+s))
    (hn : CL M k ≠ [])
    (ge : (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o k) :
    Echo M d j t s k := by
  have hm := cl_mem_children hk
  have hl := (mem_children hm).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := (h.rank _ ((mem_children hm).1.trans hl)).2.1 _ hm cnt.1 cnt.2
  have hrv := (h.rank _ hl).1.trans hr
  have mid : entry M 1 k = entry M 1 (j+s) := by
    rcases lt_trichotomy (entry M 1 k) (entry M 1 (j+s)) with l|e|l
    · exact ((child_below_parent H h hh ctx.prior hm hrv ctx.small l).ne eq).elim
    · exact e
    have hp := par1_of_child (mem_children_iff.mp hm).2 l
    exact ((h.higher _ k (j+s) le_rfl (hrv.trans ctx.small) hl (by omega) hp).ne eq.symm).elim
  exact ⟨hk,mid,of_not_not fun e => (row_two H.std hk e).ne mid.symm,eq,hn,ge⟩

theorem Stage.last_successor (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    {P : List T} {R : List Nat} {b : T}
    (left : kids (M.take (d+t+1)) (d+s) =
      P ++ [psi (succ ((valuation M).v (j+s))) b z])
    (right : kids M (j+s) = P ++ R.map (valuation M).o)
    (mem : ∀ k ∈ R, k ∈ CL M (j+s))
    (lt : ∀ k ∈ R, (valuation M).o k < psi (succ ((valuation M).v (j+s))) b z) :
    ∃ k ∈ R, Echo M d j t s k := by
  by_contra! no
  apply bad.unsplit
  refine ⟨P,[],_,_,b,left,right,?_⟩
  intro a y hy
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp hy
  refine ⟨eq.symm.trans_lt (lt _ hk),?_⟩
  intro hbig hsub hlt
  by_contra! ge
  have ea : a = (valuation M).v (j+s) :=
    le_antisymm (le_of_not_gt fun gt => hlt.not_ge (succ_le_of_lt gt)) hsub
  subst a
  have hc := mem k hk
  have hm := cl_mem_children hc
  have hl := (mem_children hm).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hc).2
  have hr := (h.rank _ ((mem_children hm).1.trans hl)).2.1 _ hm cnt.1 cnt.2
  have out := (output h hh hl (hr.trans ctx.small)).1
  rw [eq] at out
  obtain ⟨he,ey,_⟩ := psi.inj out
  apply no k hk
  apply ctx.echo H h hh hc he.symm
  · intro hem
    rw [hem] at ey
    exact ((z_le _).trans_lt hbig).ne ey.symm
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have size : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons valid size
  rw [left] at row
  have ht := row.1 _ (List.mem_append_right _ List.mem_cons_self)
  rw [eq,o_cl_eq cons valid size,← bad.equal]
  apply psi_le_psi_arg
  change spArg ((valuation M).v (j+s)) z (sumN (kids (M.take (d+t+1)) (d+s))) ≤ y
  rw [left,(row_append (a:=(valuation M).v (j+s)) row).2,sumN_single ht.1]
  exact ge

theorem Stage.successor (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true) (bad : OutputFailure M d j t s)
    (hc : c ∈ CL (M.take (d+t+1)) (d+s)) (hz : entry M 2 c = 0)
    (he : entry M 1 (d+s) < entry M 1 c) :
    ∃ b, (valuation (M.take (d+t+1))).o c = psi (succ ((valuation M).v (j+s))) b z := by
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have hs := Sibling.take (i:=d+t+1) H.std
  have hv' := (hv _ (by omega : d+t+1 < M.length)).1.1
  have ht : Data (M.take (d+t+1)) (d+t) := by
    refine ⟨hs,by rw [List.length_take];omega,?_⟩
    rw [List.take_take,min_eq_left (by omega)]
    exact (hv _ (by omega)).1.1
  obtain ⟨rk',hr⟩ := rk_std hs.1 hs.2
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1))) rk' (d+s) :=
    ⟨consistent hs.1 hs.2,hr,hl,fun a ha _ => hv'.ot_v a ha,fun a ha _ => hv'.ot_o a ha⟩
  have hm := cl_mem_children hc
  have hcl := (mem_children hm).2
  have hca : c < d+t+1 := by rw [List.length_take] at hcl;omega
  have sub := raised_one ht ready hm (hr _ hl).1
    (by rwa [entry_take M 2 hca])
    (by rwa [entry_take M 1 (by omega : d+s < d+t+1),entry_take M 1 hca])
  obtain ⟨b,hb⟩ := o_psi_sub ready.cons hcl
  rw [sf_ot (hv'.ot_v _ hcl),sub,add_one_eq_succ (hv'.ot_v _ hl),← bad.equal] at hb
  exact ⟨b,hb⟩

theorem OutputFailure.old_zero (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s)
    (hc : c ∈ children M (d+s)) (path : Anc0 M c (d+t))
    (hz : entry M 2 c = 0) (hl : c < d+t) :
    ∃ k, j+t ≤ k ∧ Echo M d j t s k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have mid := (bad.rise H hv h hh ctx sharp hc path).1
  have hcl := zero_take hc hz hl
  have hcl' := zero_take hc hz (by omega : c < d+t+1)
  have hp : Anc0 (M.take (d+t+1)) c (d+t) :=
    (anc0_congr_le (B:=d+t) (fun _ h => par_take M 0 _ (by omega : _ < d+t+1)) le_rfl).mpr path
  obtain ⟨A,he⟩ := last_on_path hcl path
  obtain ⟨L,R,left,right,common,_⟩ := Chain.align_kids H.std hv g ctx.within he
  have hem : L = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hma : a ∈ CL (M.take (d+t+1)) (d+s) := by simp [left,ha]
    have hs := cl_sorted (M.take (d+t+1)) (d+s)
    rw [left] at hs
    have hca := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ ha
    have := (mem_children (cl_mem_children hma)).2
    rw [List.length_take] at this
    exact not_anc_sib (cl_mem_children hcl') (cl_mem_children hma) hca.ne
      (anc_between hp _ hca.le (by omega))
  subst L
  obtain ⟨b,hb⟩ := ctx.successor H hv bad hcl' hz (by omega)
  have gt := ctx.zero_child h sharp hc hl hz path
  rw [hb] at gt
  have mem (k) (hk : k ∈ shk d (j-d) c::R) : k ∈ CL M (j+s) := by
    rw [right]
    exact List.mem_append_right _ hk
  have lt (k) (hk : k ∈ shk d (j-d) c::R) :
      (valuation M).o k < psi (succ ((valuation M).v (j+s))) b z := by
    rcases List.mem_cons.mp hk with rfl|hk
    · exact gt
    have dec := hh _ (by omega : j+s < M.length) ctx.small
    change ((CL M (j+s)).map (valuation M).o).Pairwise _ at dec
    rw [right,List.map_append,List.map_cons] at dec
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp dec).2.1).1 _
      (List.mem_map_of_mem hk)).trans_lt gt
  obtain ⟨k,hk,echo⟩ := ctx.last_successor H hv h hh bad
    (P:=A.map (valuation (M.take (d+t+1))).o)
    (by rw [Divergence.kids,left,List.map_append,List.map_singleton,hb])
    (by rw [Divergence.kids,right,List.map_append,common]) mem lt
  refine ⟨k,?_,echo⟩
  have hxc := (mem_children hc).1
  have ne : k ≠ shk d (j-d) c := by
    intro e
    have hm := echo.same
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
    rw [e,show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hm
    have := (g.same u (by omega)).2.1
    have := (g.same s ctx.within).2.1
    omega
  have hR := (List.mem_cons.mp hk).resolve_left ne
  by_contra! early
  have hold := zero_take (cl_mem_children echo.child) echo.zero early
  have eq := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,he,
    List.map_append,List.map_singleton] at eq
  rw [eq] at hold
  have order := cl_sorted M (j+s)
  rw [right,← List.singleton_append,← List.append_assoc] at order
  exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 k hold k hR)

#print axioms Stage.last_successor
#print axioms OutputFailure.old_zero
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

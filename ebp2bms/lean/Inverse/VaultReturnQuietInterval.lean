import Inverse.VaultReturnDirectHigh

/-! # Stability between the last active ancestor and a cut without an upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem quiet_interval (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hl : u < M.length) (closed : ∀ j, i < j → j < u → ¬ Anc0 M j u)
    (stop : upg M (u-1) = none) (lo : i < j) (hi : j < u)
    (small : rk true j < rk true n) :
    (valuation (M.take u)).o j = (valuation M).o j := by
  have st := Sibling.take (i:=u) H.std
  have con := consistent st.1 st.2
  have good := (hv u hl).1.1
  suffices ∀ N, N < rk true n → ∀ j, i < j → j < u →
      (rk true j ≤ N → (valuation (M.take u)).o j = (valuation M).o j) ∧
      (rk false j ≤ N → (valuation (M.take u)).v j = (valuation M).v j) from
    (this _ small j lo hi).1 le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro sm j lo hi
    have jl := hi.trans hl
    have old : j < (M.take u).length := by rw [List.length_take];omega
    have rc := h.rank j jl
    have off := closed j lo hi
    constructor
    · intro le
      have cl := of_not_not (fun ne => off (growing_list H.std hv hi hl ne))
      have step := rc.1.trans_le le
      rw [o_cl_eq con good old,(output h hh jl (le.trans_lt sm)).1,cl,
        (ih _ step (step.trans sm) j lo hi).2 le_rfl,t2B]
      have same : (CL (M.take u) j).map (valuation (M.take u)).o =
          (CL (M.take u) j).map (valuation M).o := by
        apply List.map_congr_left
        intro k mem
        have child := cl_mem_children mem
        have := (mem_children child).1
        have := (mem_children child).2
        rw [List.length_take] at this
        have lt := (rank_at_child h (show k ∈ CL M j by rwa [cl])).trans_le le
        exact (ih _ lt (lt.trans sm) k (by omega) (by omega)).1 le_rfl
      rw [same]
    intro le
    by_cases pos : entry M 1 j = 0
    · rw [(con _ old).2,(h.cons _ jl).2,vRhs,vRhs,entry_take M 1 hi,if_pos pos,if_pos pos]
    have dep := rc.2.2 pos
    by_cases bot : entry M 2 j = 0
    · cases jump : upg M j with
      | none => exact (plain H.std hv hl.le hi bot jump).symm
      | some k =>
        have next : j+1 < u := by
          by_contra! bad
          rw [show j = u-1 by omega,stop] at jump
          contradiction
        have jump' := (upg_take M next).trans jump
        rw [left_jump H.std hv hl next jump,upgraded h jl (le.trans_lt sm) pos bot jump]
        obtain ⟨_,_,_,_,eq|⟨_,lt⟩⟩ := upg_spec jump
        · have lt := (dep.2.1 bot k jump).trans_le le
          exact (ih _ lt (lt.trans sm) k (by omega) (by omega)).2 le_rfl
        exact read_prefix H.std hv hi lt hl.le (.inr jump')
    have X := (sInvXJ_std H.std.1 H.std.2).1
    obtain ⟨d,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
    have prev : par (M.take u) 1 j = some d := by rw [par_take _ _ _ hi,hp]
    have lt := par_lt _ _ _ _ hp
    have base := read_prefix H.std hv hi lt hl.le (.inl prev)
    have ot := good.ot_v _ (lt.trans old)
    have pieces : Pieces (RowsAt M j) := pieces_iff.mpr (fun e he eq k hk =>
      ⟨h.out _ (mem_children hk).2 ((dep.2.2 bot e he eq k hk).trans_le le |>.trans sm),
       o_psi_form h.cons (mem_children hk).2⟩)
    have past : Pieces (RowsAt (M.take u) j) := pieces_iff.mpr
      (fun _ _ _ _ ch => single_o con good (mem_children ch).2)
    rw [subscript con old (by rwa [entry_take M 1 hi]) (by rwa [entry_take M 2 hi]) prev ot past,
      subscript h.cons jl pos bot hp (by rwa [← base]) pieces,base,blocks_at_cut H.std hi hl off]
    apply congrArg (add _)
    apply congrArg weight
    unfold blocks
    apply List.map_congr_left
    intro e he
    obtain ⟨ch,eq⟩ := List.mem_filter.mp he
    have eq := of_decide_eq_true eq
    have := (mem_children ch).1
    have len := (mem_children ch).2
    rw [List.length_take] at len
    rw [col_take M (by omega),bump_take M hi] at eq
    rw [children_take,List.mem_filter] at ch
    apply List.map_congr_left
    intro k hk
    have := (mem_children hk).1
    rw [children_take,List.mem_filter] at hk
    have := of_decide_eq_true hk.2
    have step := (dep.2.2 bot e ch.1 eq k hk.1).trans_le le
    exact (ih _ step (step.trans sm) k (by omega) (by omega)).1 le_rfl



theorem ZeroBridge.stop_jump (hs : standard M) (f : ZeroBridge M x b a (x+s) (a+s))
    (gap : HeartGap M x a r u) (old : s < u)
    (ch : x+u ∈ children M (x+s)) (jump : upg M (x+u-1) = some (x+u)) :
    upg M (a+u-1) = none := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
  rw [show x+(q+1)-1=x+q by omega] at jump
  rw [show a+(q+1)-1=a+q by omega]
  obtain ⟨p,hp,hq,col',_⟩ := upg_spec jump
  have pc := par0_of_upgshape hq (e0_of_col col')
  rw [(mem_children_iff.mp ch).2] at pc
  obtain rfl := Option.some.inj pc
  have xl := (mem_children ch).2
  have := gap.size
  have gd := le1_par1_up f.left.guard hp (by omega)
  have peer := (gap.same.guarded (by omega : q < q+1) (by omega) (by omega)).mp gd
  have := par_lt _ _ _ _ hp
  have path := (gap.same.ancestor (by omega : q ≤ q+1) (by omega : s ≤ q)
    (gap.same.depth (by omega : q < q+1))).mp (anc0_of_par _ _ _ _ hp)
  obtain ⟨k,pk,under⟩ := le1_par1_down peer (by omega)
  rw [Option.eq_none_iff_forall_ne_some]
  intro e up
  have le := f.direct_guard hs gap old xl ch path rfl up pk
  have ka : k = a := by have := (row_one under).le;omega
  subst k
  have parent := gap.same.pull_parent hs (by omega : q < q+1) xl.le (by omega)
    (show par M 1 (a+q) = some (a+0) by simpa using pk)
  rw [hp] at parent
  have eq := Option.some.inj parent
  have : s = 0 := by omega
  subst s
  exact lt_irrefl _ f.left.high

#print axioms ZeroBridge.stop_jump
#print axioms quiet_interval
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLayerGuard

/-! # A hidden child and the first visible grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered
theorem stop_jump (hs : standard M) (f : ActivePath.ZeroBridge M x b a (x+s) (a+s))
    (gap : LayerGap M x a u) (old : s < u)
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
  have := gap.room
  have gd := le1_par1_up f.left.guard hp (by omega)
  have peer := (gap.guard (by omega : q < q+1) (Nat.zero_le q)).mp gd
  have := par_lt _ _ _ _ hp
  have path := (gap.anc (by omega : q < q+1) (by omega : s ≤ q)).mp (anc0_of_par _ _ _ _ hp)
  obtain ⟨k,pk,under⟩ := le1_par1_down peer (by omega)
  rw [Option.eq_none_iff_forall_ne_some]
  intro e up
  have le := direct_guard hs f gap old ch path rfl up pk
  have := (row_one under).le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ k)
  have parent := (gap.toLayer.parent_iff hs (by omega : q < q+1)).mpr pk
  rw [hp] at parent
  have eq := Option.some.inj parent
  omega

theorem hidden (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (row : MatchedRow M x b a u s q A D F) (len : x+u < b) (size : b < M.length)
    (br : ActivePath.ZeroBridge M x b a (x+s) (a+s)) (gap : LayerGap M x a u)
    (ch : x+u ∈ children M (x+s)) (high : entry M 1 (x+u) = entry M 1 (x+s)+1)
    (hidden : x+u ∉ CL (M.take (x+u+1)) (x+s)) (sm : rk true (a+s) < rk true n) :
    (valuation M).o (a+q) < (valuation (M.take b)).o (x+q) := by
  have mem : a+q ∈ CL (M.take (a+u)) (a+s) := by simp [row.peer]
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children mem)
  rw [List.length_take] at le
  have jump := (unseen_child H.std ch high (by omega) hidden).1
  have stop := stop_jump H.std br gap (by omega) ch jump
  have old := hidden_row H.std hv ch (by omega : x+u < x+u+1)
    (by rw [Nat.add_sub_cancel];exact .refl _) hidden
  have closed (j) (lo : a+s < j) (hi : j < a+u) (path : Anc0 M j (a+u)) : False := by
    have up := (gap.anc (by omega : j-a < u) (by omega : s ≤ j-a))
    by_cases ha : Anc0 M (a+s) (a+u)
    · have peer := direct_peer H.std gap (by omega) ch ha
      have := (anc0_par path (by omega) (mem_children_iff.mp peer).2).le
      omega
    have := (mem_children ch).1
    have mid := up.mp (anc_between (anc0_of_child ch) _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega)] at mid
    exact ha (mid.trans path)
  have rank := rank_at_child h (show a+q ∈ CL M (a+s) by simp [row.right])
  rw [← quiet_interval H hv h hh gap.room closed stop lt (by omega) (rank.trans sm)]
  exact row.old_gain H.std hv len size (anc0_of_child ch) old




theorem Core.grand_guard (hs : standard M) (hv : Prior M)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (ch : x+q ∈ children M (x+z')) (inside : q < u) (top : entry M 2 (x+q) = 1)
    (leaf : x+u ∈ children M (x+q)) (bot : entry M 2 (x+u) = 0)
    (right : a+u ∈ children M (a+q)) :
    ∃ j, TRIO.le1 M j (a+z') ∧ j ≤ a+z' ∧ entry M 1 (a+u) ≤ entry M 1 j ∧
      (valuation M).v j < (valuation (M.take b)).v (x+u) := by
  have := cur.old
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp right).2
  have := c.frame.gap.depth _ inside
  have := c.frame.gap.depth _ cur.old
  have guard := c.path_guard hs hv cur
  unfold PathGuard at guard
  rw [show x+z'+(u-z')=x+u by omega,show a+z'+(u-z')=a+u by omega] at guard
  obtain ⟨j,g,mid,gt⟩ := guard bot (fun _ => grand_par hs ch top leaf) (by omega)
  exact ⟨j,g,(row_one g).le,mid,gt⟩

theorem Core.first_zero (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (child : x+q ∈ children M (x+z')) (inside : q < u)
    (leaf : x+u ∈ children M (x+q)) (bot : entry M 2 (x+u) = 0)
    (mem : a+q ∈ CL M (a+z')) (empty : CL (M.take (a+u)) (a+q) = [])
    (le : (valuation M).v (a+q) ≤ (valuation (M.take b)).v (x+q)) :
    (valuation M).o (a+q) < (valuation (M.take b)).o (x+q) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have rank := (rank_at_child h mem).trans cur.smaller
  have sm := rank.trans c.small
  have st := Sibling.take (i:=b) H.std
  have good := (hv _ f.size).1.1
  have cons := consistent st.1 st.2
  have hl : x+q < (M.take b).length := by rw [List.length_take];omega
  have al : a+q < M.length := by omega
  have floor := counted_floor cons good (zero_take leaf bot f.len)
  rw [(output h hh al sm).1,o_cl_eq cons good hl]
  apply psi_lt_psi_z_iff.mpr
  rcases le.lt_or_eq with lt|idx
  · exact .inl lt
  refine .inr ⟨idx,lt_of_lt_of_le ?_ floor⟩
  unfold t2B
  change _ < step ((valuation M).v (a+q)) z ((valuation (M.take b)).v (x+u)) z z
  apply smaller (isOT_psi_zz (good.ot_v _ (by rw [List.length_take];omega)))
    _ (List.forall_mem_map.mpr (output h hh al sm).2)
  intro w' e he
  obtain ⟨k',hk,e'⟩ := List.mem_map.mp he
  have path := growing_list H.std hv (by omega : a+q < a+u) f.gap.room
    (by rw [empty];exact List.ne_nil_of_mem hk)
  have right := direct_peer H.std f.gap inside leaf path
  have late : a+u ≤ k' := by
    by_contra! lt
    have bad := cl_earlier right hk lt
    rw [empty] at bad;contradiction
  have top := (cur.all _ child (by omega)).2
  obtain ⟨g',g,lo,mid,big⟩ := c.grand_guard H.std hv cur.toZeroNode child inside top leaf bot right
  have peer := cl_mem_children mem
  have hi := row_two H.std mem (by rw [f.gap.bot _ inside,top];decide)
  have gd := le1_par1_up g (par1_of_child (mem_children_iff.mp peer).2 hi) al
  have := (mem_children peer).1
  have small := strict_guard h gd (by omega) ((h.rank _ al).1.trans sm)
  have sub := cl_mem_children hk
  have kl := (mem_children sub).2
  have rk' := rank_at_child h hk
  have lower := (child_mid H.std right sub late).trans mid
  have bound := child_ceiling H h hh (fun nn l => c.prior nn (l.trans rank)) gd sub
    ((h.rank _ kl).1.trans rk') sm (lower.trans_lt ((guard_mid_le g).trans_lt hi)) lower
  have ev := (output h hh kl (rk'.trans sm)).1
  rw [e'] at ev
  have below := (psi.inj ev).1.trans_le bound
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (below.trans_lt big)),
    fun _ ge => ((below.trans_lt small).not_ge ge).elim⟩


end Layered


namespace Layered

theorem Core.deep (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z')))
    (leaf : x+u ∈ children M (x+z')) :
    False := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := cur.old
  have bound := c.bound
  obtain ⟨q,A,D',F',up,old,row⟩ := zero_row H.std hv f bound cur.toZeroNode cur.more
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M x u m q := ⟨sub,old,direct_closed leaf up old,nb⟩
  have rank := cur.smaller
  have sm := rank.trans c.small
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  by_cases fresh : x+u ∈ CL (M.take (x+u+1)) (x+z')
  · exact c.direct H hv ht h hh cur.toZeroNode lose leaf fresh
  have high : entry M 1 (x+u) = entry M 1 (x+z')+1 := by
    have := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp leaf).2
    by_contra ne
    exact fresh (zero_take leaf (flat_zero H.std cur.left.here (by omega) leaf) (by omega))
  exact (hidden H hv h hh row f.len f.size cur.target f.gap leaf high fresh sm).not_ge
    (head_le (row.cancel lose))

end Layered

#print axioms Layered.Core.deep
#print axioms Layered.Core.first_zero
#print axioms Layered.hidden
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

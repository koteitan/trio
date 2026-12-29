import Inverse.VaultReturnLiveNode

/-! # Bound the middle parent by the last active comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


theorem earlier_parent (path : Anc0 M i j) (lim : entry M 0 k ≤ entry M 0 i)
    (jump : upg M j = some k) (hp : par M 1 j = some p) : p < i := by
  obtain ⟨c,pc,hk,col',cases⟩ := upg_spec jump
  rw [hp] at pc
  obtain rfl := Option.some.inj pc
  have pk := e0_of_col col'
  rcases anc0_total (anc0_of_par M 1 _ _ hp) path with h|h
  · exact h.le.lt_of_ne (by rintro rfl;omega)
  by_cases he : i = p
  · subst p;omega
  have := anc0_e0_lt h he
  omega

theorem ZeroBridge.direct_guard (hs : standard M) (br : ZeroBridge M x b a (x+l) (a+l))
    (gap : HeartGap M x a r u) (old : l < u) (size : x+u < M.length)
    (child : x+u ∈ children M (x+l))
    (path : Anc0 M (a+l) (a+q)) (end' : u = q+1)
    (jump : upg M (a+q) = some k) (hp : par M 1 (a+q) = some p) : p < a+l := by
  have := gap.size
  have := gap.same.depth old
  have := gap.same.base gap.pos (by omega)
  have := br.offset
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r1s _ _ (mem_children_iff.mp child).2
  have := X.z2 (x+u)
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [heartCol,TRIO.collt] at drop
  apply earlier_parent path _ jump hp
  by_cases eq : k = a+q+1
  case neg =>
    have h := upg_climb_e0 jump eq
    rw [show a+q+1=a+u by omega] at h
    omega
  rw [show k=a+u by omega] at jump ⊢
  obtain ⟨t,he,hq,col',_⟩ := upg_spec jump
  rw [hp] at he
  obtain rfl := Option.some.inj he
  have dep := e0_of_col col'
  by_contra! bad
  have eq := anc0_eq_of_e0 (anc0_of_par _ _ _ _ hp) path (by omega)
  subst p
  have := par1_entry_lt hq
  have := e2_of_col col'
  have := br.right.here
  split at drop <;> omega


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
  have := (row_one under).le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ k)
  have parent := gap.same.pull_parent hs (by omega : q < q+1) xl.le (by omega) pk
  rw [hp] at parent
  have eq := Option.some.inj parent
  omega

set_option maxHeartbeats 600000 in
theorem RisingCall.leaf_parent (hs : standard M) (gap : HeartGap M x a r u)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z')
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p ≤ a+z' := by
  have := gap.size
  have xl := (mem_children leaf).2
  have := pt.old
  have := cur.old
  have := (mem_children pt.child).1
  have old : t < u := by omega
  have path := anc_between pt.path (x+t) (by omega) (by omega)
  have peer := (gap.same.ancestor old.le (by omega : q ≤ t) (gap.same.depth old)).mp path
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have pc := gap.same.child_inside hs gap.size.le pt.old pt.child
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp pc).2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := gap.same.depth pt.old
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [TRIO.collt,heartCol] at drop
  have depth : entry M 0 k ≤ entry M 0 (a+q)+1 := by
    by_cases e : k = a+t+1
    · rw [show k = a+u by omega];omega
    have lt := upg_climb_e0 jump e
    rw [show a+t+1 = a+u by omega] at lt;omega
  obtain ⟨b',hb,_,col',_⟩ := upg_spec jump
  rw [hp] at hb
  cases hb
  have := e0_of_col col'
  have sub := anc0_of_par _ _ _ _ hp
  have parent := anc0_total sub peer
  have ne : p ≠ a+q := by
    rintro rfl
    exact par1_e2_ne_one X.loc.2.1 hp ((e2_of_col (gap.same _ pt.old)).trans top)
  have up := parent.resolve_right (fun h => by have := anc0_e0_lt h ne.symm;omega)
  exact (anc0_par up ne (mem_children_iff.mp pc).2).le

theorem RisingCall.direct_parent (hs : standard M) (gap : HeartGap M x a r u)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z') (nil : CL (M.take (x+u)) (x+q) = [])
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (bot : entry M 2 (x+t) = 0)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p < a+z' := by
  apply (RisingCall.leaf_parent hs gap pt cur leaf last jump hp).lt_of_ne
  rintro rfl
  have := pt.old
  have xl := (mem_children leaf).2
  have path := anc_between pt.path (x+t) (by omega) (by omega)
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have turn := gap.same.pull_parent hs (by omega : t < u) xl.le gap.size.le hp
  have e : x+u = x+t+1 := by omega
  rw [e] at leaf nil
  exact high_no_parent hs pt.child mid top leaf path nil bot turn

end ActivePath



set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| ActivePathTransport.recheck [
    ``ZeroTrack.pivot,
    ``AllRaised.active_call,
    ``AllRaised.split_call,
    ``AllRaised.row,
    ``RisingCall.peer,
    ``CountedSpan.zero_path_guard,
    ``zero_path_direct,
    ``MatchedRow.hidden,
    ``MatchedRow.direct_low,
    ``RisingOutput.motion,
    ``RisingOutput.row,
    ``RisingCall.off_leaf,
    ``RisingOutput.edge]

#print axioms ActivePath.AllRaised.split_call
#print axioms ActivePath.RisingOutput.motion
#print axioms ActivePath.ZeroBridge.stop_jump
#print axioms ActivePath.RisingCall.direct_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

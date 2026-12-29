import Inverse.VaultReturnLayerWeight

/-! # A changing index leads to a lower active comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

open Cut.BumpAt
namespace Broad
structure BumpWindow (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  pos : 0 < m
  top : entry M 2 (x+m) = 1
  empty : CL (M.take (x+u)) (x+m) = []
  rank : Cut.Broad.BumpAt M p n rk (a+m)
  link : Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  bound : ∀ c ∈ children (M.take (x+u)) (x+m), x+u ∈ children M c →
    ∀ k ∈ children M (c+(a-x)), a+u ≤ k →
      (valuation M).o k < (valuation (M.take b)).o (x+u)


end Broad
end Layered

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| LayerTransport.recheck [``Broad.BumpWindow.closed]

namespace Layered
theorem lower_choice (hs : standard M) (hv : Prior M)
    (g : StableFrame M x b a r u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    (f : BumpChoice M x b a u q y e) : LowerChoice M x b x a u z' e := by
  have := f.old
  have := (mem_children f.under.1).1
  have := (mem_children f.child).1
  have := (mem_children pt.child).1
  have := g.len
  have := g.size
  have := g.gap.room
  obtain ⟨hc,eq⟩ := f.under
  have he := f.child
  rw [children_take,List.mem_filter] at hc he
  rw [col_take M (by omega),bump_take M (by omega)] at eq
  have := bump_e1 eq
  have := f.lower hs pt.path (by omega)
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have left : LowerLink M (x+z') (x+e) :=
    .previous pt.child (.previous hc.1 (.single he.1 (by omega)) (by omega)) (by omega)
  refine ⟨by omega,f.old,left,(g.gap.toLayer.lower f.old (by omega : z' ≤ e)).mp left,left,
    grand_zero hs hc.1 eq he.1,f.rev,f.motion,?_⟩
  intro inc j lo hi
  have parent := (g.gap.anc (by omega : j-a < u) (by omega : q ≤ j-a)).mp
    (anc_between pt.path (x+(j-a)) (by omega) (by omega))
  rw [show a+(j-a)=j by omega] at parent
  have ch : a+y ∈ children (M.take (a+u)) (a+q) := by
    rw [children_take,List.mem_filter]
    exact ⟨Layered.child hs g.gap.toLayer (by omega) hc.1,decide_eq_true (by omega)⟩
  have child : a+e ∈ children (M.take (a+u)) (a+y) := by
    rw [children_take,List.mem_filter]
    exact ⟨Layered.child hs g.gap.toLayer (by omega) he.1,decide_eq_true (by omega)⟩
  have tq := (g.gap.bot _ pt.old).trans top
  have ty : entry M 2 (a+y) = 1 :=
    (g.gap.bot _ (by omega : y < u)).trans (e2_of_col eq)
  obtain ⟨A,ea⟩ := grew_last hs hv g.gap.room.le (by rw [entry_take M 2 (by omega),tq];decide)
    ch (anc0_of_child child) (by omega) inc
  obtain ⟨B,eb⟩ := grew_last hs hv g.gap.room.le (by rw [entry_take M 2 (by omega),ty];decide)
    child (.refl _) (by omega) inc
  have size : j < (M.take (a+u)).length := by rw [List.length_take];omega
  have h := anc0_last_child (show (children (M.take (a+u)) (a+q)).getLast? = some (a+y) by simp [ea])
    (anc0_to_take parent hi) (by omega) size
  exact anc0_of_take (anc0_last_child (by simp [eb]) h lo size)



set_option maxHeartbeats 950000 in
theorem Core.choose_bump (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Cut.Broad.BelowRank M rk (rk true a)) (sharp : Cut.Broad.Sharp M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (index : RisingIndex M rk x b a u n z' q)
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z'))) :
    ∃ y e, BumpChoice M x b a u q y e := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨_,mid,bot⟩ := peer H.std f pt cur
  have rank := index.small.trans cur.smaller
  have atB : Cut.Broad.BumpAt M p n rk (a+q) := ⟨by omega,bot,index.gain.small,
    fun nn h' => c.prior nn (h'.trans rank),fun g' call q le' sm =>
      lower g' call q le' (sm.trans rank)⟩
  have win : Layered.Broad.BumpWindow M p n rk x b a (entry M 1 a - entry M 1 x) u q :=
    ⟨f.gap,f.before,f.len,f.size,pt.old,by omega,top,index.empty,atB,f.link,
      c.bound_tail H hv ht h hh cur pt index atB⟩
  have deep := c.index_deep H hv ht h hh lower cur pt index lose
  obtain ⟨j',hj,path⟩ := child_toward pt.path (by omega) (by omega)
  have old := path.le.lt_of_ne (by intro e;subst j';contradiction)
  have mem : j' ∈ children (M.take (x+u)) (x+q) := by
    rw [children_take,List.mem_filter];exact ⟨hj,decide_eq_true old⟩
  obtain ⟨pl,_,le,_⟩ := weights H hv h f pt cur index
  by_contra none
  apply win.closed H hv h hh pl le (fun g lt sm => sharp g lt (sm.trans rank)) _ _ mem path
  intro c' hc e he
  have hb := Cut.BumpAt.mem_bumps.mp (show c' ∈ Cut.BumpAt.bumps (M.take (x+u)) (x+q) by
    rw [(win.common H.std).1];exact hc)
  have := (mem_children hc).1
  have := (mem_children he).1
  have el := (mem_children he).2
  rw [List.length_take] at el
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c')
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  rw [show x+w'+(a-x)=a+w' by omega]
  exact ⟨le_of_not_gt (fun lt => none ⟨_,_,by omega,hb,he,lt.le,.inr lt⟩),
    fun rev ha => none ⟨_,_,by omega,hb,he,rev,.inl ha⟩⟩


end Layered


namespace Layered
variable {D' F' : List Nat}

theorem Core.raised_win (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Cut.Broad.BelowRank M rk (rk true a)) (sharp : Cut.Broad.Sharp M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (stop : ∀ e, z' < e → ¬ ActivePath.ZeroNode M rk x b i a u m l e) :
    Outrun (kids (M.take b) (x+z')) (kids M (a+z')) := by
  by_contra lose
  have deep := c.deep H hv ht h hh cur lose
  have br : HighBranch M (x+z') (x+u) := by
    refine ⟨cur.active,?_⟩
    intro e ch le
    exact cur.all _ ch (le.lt_of_ne (by rintro rfl;contradiction))
  have no (e) (choice : LowerChoice M x b x a u z' e) : False :=
    stop _ choice.late (c.lower_step H hv ht h hh cur.toZeroNode choice)
  obtain ⟨q,pt⟩ := c.active_call H hv ht h hh lower cur br deep lose
  rcases c.split_call H hv ht h hh cur pt with idx|out
  · obtain ⟨y,e,f⟩ := c.choose_bump H hv ht h hh lower sharp cur pt idx lose
    exact no _ (lower_choice H.std hv c.frame cur pt f)
  obtain ⟨e,pair⟩ := c.output_pair H hv ht h hh cur pt out no
  have := (mem_children pt.child).1
  have := (mem_children pair.child).1
  exact stop e (by omega) (c.pair_step H hv ht h hh cur pt out pair)

set_option maxHeartbeats 950000 in
theorem Core.win (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Cut.Broad.BelowRank M rk (rk true a)) (sharp : Cut.Broad.Sharp M rk (rk true a))
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (stop : ∀ e, z' < e → ¬ ActivePath.ZeroNode M rk x b i a u m l e)
    :
    Outrun (kids (M.take b) (x+z')) (kids M (a+z')) := by
  by_contra lose
  have f := c.frame
  have := f.len
  have := f.size
  have := cur.old
  have more : z'+1 < u := by
    by_contra! le
    have eq' : x+u = x+z'+1 := by omega
    have sub := cur.active
    rw [eq'] at sub
    have seen := child_of_grand (Sibling.take (i:=x+u+1) H.std)
      (by rw [entry_take M 2 (by omega),cur.left.here])
      (anc0_to_take sub (by omega)) (by rw [List.length_take];omega)
    rw [← eq'] at seen
    have child := cl_mem_children seen
    rw [children_take,List.mem_filter] at child
    exact c.direct H hv ht h hh cur lose child.1 seen
  obtain ⟨j',hj,ha⟩ := child_toward cur.active (by omega) (by omega)
  have := (mem_children hj).1
  have := ha.le
  by_cases bot : entry M 2 j' = 0
  · rcases ha.le.lt_or_eq with old|rfl
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j')
      obtain ⟨A,ea⟩ := last_on_path (zero_take hj bot old) ha
      have bound := c.bound
      obtain ⟨D',F',row⟩ := BranchBounds.row H.std hv f bound cur.path ea
      exact stop _ (by omega : z' < e) (c.child_step H hv ht h hh cur
        hj bot (by omega) ha (head_le (row.cancel lose)))
    exact c.direct H hv ht h hh cur lose hj (zero_take hj bot (by omega))
  apply lose
  apply c.raised_win H hv ht h hh lower sharp _ stop
  refine ⟨cur,more,anc_between cur.active _ (by omega) (by omega),cur.bridge,?_⟩
  intro e ch old
  have le : e ≤ j' := le_of_not_gt fun lt =>
    not_anc_sib hj ch lt.ne (anc_between ha _ lt.le old.le)
  have ne : entry M 2 e ≠ 0 := fun zero =>
    bot (ZeroChild.zero H.std ⟨ch,cur.left.here,zero⟩ hj le)
  have up := lt_of_not_ge (fun lo => ne (flat_zero H.std cur.left.here lo ch))
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.z2 e
  have := X.r1s _ _ (mem_children_iff.mp ch).2
  exact ⟨by omega,by omega⟩


end Layered

#print axioms Layered.Core.win
#print axioms Layered.Core.choose_bump
#print axioms Layered.lower_choice
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

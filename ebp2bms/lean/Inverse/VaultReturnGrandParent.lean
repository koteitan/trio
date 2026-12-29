import Inverse.VaultReturnGrandActive

/-! # Control of a final upgrade at a direct difference under a high child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem high_no_parent (hs : standard M) (child : q ∈ children M i)
    (hi : entry M 1 q = entry M 1 i + 1) (top : entry M 2 q = 1)
    (leaf : j+1 ∈ children M q) (sub : Anc0 M q j)
    (nil : CL (M.take (j+1)) q = []) (bot : entry M 2 j = 0) :
    par M 1 j ≠ some i := by
  intro hp
  have := sub.le
  have jl := (mem_children leaf).2
  have cap := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),top]) nil
  obtain ⟨e,hc,anc⟩ := child_toward sub (by rintro rfl;omega) (by omega)
  have := anc.le
  have bump := bump_of_topped (Sibling.take hs)
    (show e ∈ children (M.take (j+1)) q by
      rw [children_take,List.mem_filter]
      exact ⟨hc,decide_eq_true (by omega)⟩) cap
  rw [col_take M (by omega),bump_take M (by omega)] at bump
  have : entry M 2 e = 1 := e2_of_col bump
  obtain ⟨k,hk,path⟩ := child_toward anc (by rintro rfl;omega) (by omega)
  have gd := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (by omega))) hp (by omega)
  have ik := (anc0_of_child child).trans ((anc0_of_child hc).trans (anc0_of_child hk))
  have lt := (le1_window gd.2.1 (row_one gd)).mp gd k ik path
    (by have := (mem_children child).1;have := (mem_children hc).1;have := (mem_children hk).1;omega)
  have triple := triple_of_high hs (show High M q from ⟨e,k,hc,bump,hk,by omega⟩)
  have one := (triple.only hs).1
  rw [one] at hc leaf
  have := List.mem_singleton.mp hc
  have := List.mem_singleton.mp leaf
  omega

set_option maxHeartbeats 600000 in
theorem RisingCall.direct_parent (hs : standard M) (gap : HeartGap M x a r u)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z') (nil : CL (M.take (x+u)) (x+q) = [])
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (bot : entry M 2 (x+t) = 0)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p ≤ a := by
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
  by_cases small : entry M 0 k ≤ entry M 0 (a+z')
  · exact cur.right.shallow_parent hs ((anc0_of_child pc).trans peer) small (by omega) jump hp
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
  have eq : p = a+z' := anc0_eq_of_e0 sub ((anc0_of_child pc).trans peer)
    (by have := anc0_e0_lt up ne;omega)
  subst p
  have turn := gap.same.pull_parent hs old xl.le gap.size.le hp
  have e : x+u = x+t+1 := by omega
  rw [e] at leaf nil
  exact (high_no_parent hs pt.child mid top leaf path nil bot turn).elim


theorem AllRaised.bump_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (rise' : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (nil : CL (M.take (d+s+u)) (d+s+q) = [])
    (child : d+s+u ∈ children M (d+s+q))
    {mode : Bool} (pt : PastNode M (d+s) u m w') (gt : q < w')
    (sm : rk mode (a+w') < rk true a) :
    ¬ PastStrict M (d+s) (d+t+1) a w' mode := by
  intro bad
  have f := cnt.frame
  have := cur.more
  have := f.len
  have := f.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := pt.seek H hv h hh f bound hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  exact past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => rise'.direct_parent H.std gap cur nil child end' bot jump hp)


#print axioms AllRaised.bump_upper
#print axioms RisingCall.direct_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

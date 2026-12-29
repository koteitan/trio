import Inverse.VaultReturnBumpGuard

/-! # An active change of index forces a comparison beneath a matched bump -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


open BumpAt

structure BumpChoice (M : Mat) (x b a u q y e : Nat) : Prop where
  old : e < u
  under : Under (M.take (x+u)) (x+q) (x+y)
  child : x+e ∈ children (M.take (x+u)) (x+y)
  rev : (valuation (M.take b)).o (x+e) ≤ (valuation M).o (a+e)
  motion : Anc0 M (x+e) (x+u) ∨ (valuation (M.take b)).o (x+e) < (valuation M).o (a+e)

set_option maxHeartbeats 700000 in
theorem AllRaised.choose_bump (H : Data M p) (hv : Prior M)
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
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z'))) :
    ∃ y e, BumpChoice M (d+s) (d+t+1) a u q y e := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨_,mid,bot⟩ := pt.peer H.std f cur
  have rank := index.small.trans (cur.smaller.trans_le (last.path.move last.toVisit).rank)
  have atB : Broad.BumpAt M p n rk (a+q) := ⟨by omega,bot,index.gain.small,
    fun nn h' => ctx.prior nn (h'.trans rank),fun g' call q le' sm =>
      ctx.lower g' call q le' (sm.trans rank)⟩
  have win : Broad.BumpWindow M p n rk (d+s) (d+t+1) a (r+1) u q :=
    ⟨gap,f.before,f.len,f.size,pt.old,by omega,top,index.empty,atB,f.link,
      pt.bound_tail H hv ht h hh ctx rise eq last v gap slot cnt cur index atB⟩
  have deep := cur.index_deep H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index lose
  obtain ⟨j',hj,path⟩ := child_toward pt.path (by omega) (by omega)
  have old := path.le.lt_of_ne (by intro e;subst j';contradiction)
  have mem : j' ∈ children (M.take (d+s+u)) (d+s+q) := by
    rw [children_take,List.mem_filter];exact ⟨hj,decide_eq_true old⟩
  obtain ⟨pl,_,le,_⟩ := pt.weights H hv h f cur index
  by_contra none
  apply win.closed H hv h hh pl le (fun g lt sm => sharp g lt (sm.trans rank)) _ _ mem path
  intro c' hc e he
  have hb := mem_bumps.mp (show c' ∈ bumps (M.take (d+s+u)) (d+s+q) by
    rw [(win.common H.std).1];exact hc)
  have := (mem_children hc).1
  have := (mem_children he).1
  have el := (mem_children he).2
  rw [List.length_take] at el
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ c')
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ e)
  rw [show d+s+w'+(a-(d+s))=a+w' by omega]
  exact ⟨le_of_not_gt (fun lt => none ⟨_,_,by omega,hb,he,lt.le,.inr lt⟩),
    fun rev ha => none ⟨_,_,by omega,hb,he,rev,.inl ha⟩⟩

variable {e : Nat}
theorem BumpChoice.lower (hs : standard M) (f : BumpChoice M x b a u q y e)
    (path : Anc0 M (x+q) (x+u)) (size : x+u < M.length) :
    entry M 1 (x+e) < entry M 1 (x+q) := by
  have := f.old
  have := (mem_children f.under.1).1
  have := (mem_children f.child).1
  by_contra! le
  have big : High (M.take (x+u)) (x+q) :=
    ⟨_,_,f.under.1,f.under.2,f.child,by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact le⟩
  have tr := (triple_of_high (Sibling.take hs) big).lift
  have h1 := anc0_last_child (show (children M (x+q)).getLast? = some (x+q+1) by rw [(tr.only hs).1];rfl)
    path (by omega) size
  have h2 := anc0_last_child (show (children M (x+q+1)).getLast? = some (x+q+2) by rw [(tr.only hs).2];rfl)
    h1 (by omega) size
  have := anc0_leaf (tr.leaf hs).2 h2
  omega


#print axioms AllRaised.choose_bump
#print axioms BumpChoice.lower
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLiveUpper

/-! # Preserve the bound on earlier upgrades across high and low children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


theorem prior_guard (path : Anc0 M i j) (jl : j < M.length)
    (hp : par M 1 j = some p) (lt : p < i) : TRIO.le1 M p i := by
  have := path.le
  have guard := le1_par1_up (le1_self (lt.trans (by omega))) hp jl
  have pa := anc_between (row_one guard) i lt.le path.le
  exact (le1_window (by omega) pa).mpr (fun _ a b n =>
    (le1_window jl (row_one guard)).mp guard _ a (b.trans path) n)

theorem before_lower (link : LowerLink M i e)
    (path : Anc0 M e j) (jl : j < M.length)
    (hp : par M 1 j = some p) (lt : p < e) : p < i := by
  have g := prior_guard path jl hp lt
  have h := link.down g lt.ne
  have low := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) lt.ne'
  exact (row_one h).le.lt_of_ne (by rintro rfl;have := link.low;omega)

theorem zero_before (hs : standard M) (ch : ZeroChild M i e)
    (path : Anc0 M e j) (jl : j < M.length) (jump : upg M j = some k)
    (hp : par M 1 j = some p) (lt : p < e) : p < i := by
  have g := prior_guard path jl hp lt
  have h := guard_below ch.child g lt.ne
  apply (row_one h).le.lt_of_ne
  rintro rfl
  obtain ⟨c,pc,hk,col',cases⟩ := upg_spec jump
  rw [hp] at pc
  cases pc
  have child : k ∈ children M p := mem_children_iff.mpr
    ⟨upg_lt jl jump,par0_of_upgshape hk (e0_of_col col')⟩
  have := e2_of_col col'
  have le : e ≤ k := by
    rcases cases with rfl|⟨past,_⟩
    · have := path.le;omega
    have eq := anc0_eq_of_e0 path past
      (((sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp ch.child).2).trans (e0_of_col col').symm)
    omega
  have := ch.zero hs child le
  omega

theorem Protected.extend (prev : Protected M x b a u z')
    (gap : HeartGap M x a r u) (late : z' < e) (link : Anc0 M (x+z') (x+e))
    (before : ∀ j k p, Anc0 M (a+e) j → j < M.length → upg M j = some k →
      par M 1 j = some p → p < a+e → p < a+z') :
    Protected M x b a u e := by
  intro v lo old path bot k p jump hp lt
  have := gap.size
  have sub := (gap.same.ancestor old.le lo (gap.same.depth old)).mp
    (anc_between path _ (by omega) (by omega))
  exact prev v (by omega) old (link.trans path) bot k p jump hp (before _ _ _ sub (by omega) jump hp lt)

theorem ZeroNode.protect_pair (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true)
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (gap : HeartGap M (d+s) a (r+1) u)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (out : RisingOutput M rk (d+s) (d+t+1) a u n z' q)
    (hi : entry M 1 (d+s+q) = entry M 1 (d+s+z')+1)
    (top : entry M 2 (d+s+q) = 1)
    (mr : entry M 1 (a+q) = entry M 1 (a+z')+1)
    (pair : LivePair M (d+s) (d+t+1) a u z' q e) :
    Protected M (d+s) (d+t+1) a u e := by
  intro v' lo old path bot k' p' jump hp lt
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := (mem_children pt.child).1
  have := (mem_children pair.child).1
  have left := (anc0_of_child pair.child).trans path
  have right := (gap.same.ancestor old.le (by omega : q ≤ v') (gap.same.depth old)).mp
    (anc_between left _ (by omega) (by omega))
  have peer := cl_mem_children out.seen
  have er := cl_mem_children pair.seen
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have ne : p' ≠ a+q := by
    rintro rfl
    exact par1_e2_ne_one X.loc.2.1 hp ((e2_of_col (gap.same _ pt.old)).trans top)
  have past := prior_guard ((gap.same.ancestor old.le lo (gap.same.depth old)).mp
    (anc_between path _ (by omega) (by omega))) (by omega) hp lt
  have le := (row_one (guard_below peer (guard_below er past lt.ne) ne)).le
  rcases le.lt_or_eq with sm|rfl
  · exact cur.protectedPath _ (by omega) old ((anc0_of_child pt.child).trans left) bot _ _ jump hp sm
  right
  have ex : ExitPoint M (d+s+z') (d+s+q) (d+s+v') := ⟨pt.child,
    anc_between left _ (by omega) (by omega),gap.same.pull_parent H.std old (by omega) gap.size.le hp,bot⟩
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std cur.left.here hi top (by omega) left)
  have zero := (e2_of_col (gap.same _ old)).trans bot
  have other : ExitPoint M (a+z') (a+q) (a+v') := ⟨peer,right,hp,zero⟩
  have prev := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have upper := other.upper H hv ht h hh (fun nn sm => ctx.prior nn (sm.trans prev))
    (prev.trans ctx.small) cur.right.here out.seen mr (by omega)
    (bottom_rank H.std hv h.rank out.seen right (by omega) zero)
  exact upper.trans_eq (out.same.symm.trans read.symm)

end ActivePath


#print axioms ActivePath.ZeroNode.protect_pair
#print axioms ActivePath.zero_before
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

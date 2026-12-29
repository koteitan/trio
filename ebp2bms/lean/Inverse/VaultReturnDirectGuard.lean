import Inverse.VaultReturnZeroActive

/-! # A direct difference forbids any new higher upgrade inside the preceding child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroBridge.direct_guard (hs : standard M) (br : ZeroBridge M x b a (x+l) (a+l))
    (gap : HeartGap M x a r u) (old : l < u) (size : x+u < M.length)
    (child : x+u ∈ children M (x+l))
    (path : Anc0 M (a+l) (a+q)) (end' : u = q+1)
    (jump : upg M (a+q) = some k) (hp : par M 1 (a+q) = some p) : p ≤ a := by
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
  apply br.right.shallow_parent hs path _ (by omega) jump hp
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

theorem direct_closed (ch : x+u ∈ children M (x+l)) (lt : l < q) (old : q < u) :
    ¬ Anc0 M (x+q) (x+u) := by
  intro path
  have h := anc0_par path (by omega) (mem_children_iff.mp ch).2
  have := h.le
  omega



theorem AllRaised.direct_upper (H : Data M p) (hv : Prior M)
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
    (child : d+s+u ∈ children M (d+s+z'))
    {mode : Bool} (pt : PastNode M (d+s) u m q) (gt : z' < q)
    (sm : rk mode (a+q) < rk true a) :
    ¬ PastStrict M (d+s) (d+t+1) a q mode := by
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
  have sub := (cur.toZeroTrack.suffix gap on (by omega : z' ≤ t') past.old).2
  exact past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => cur.target.direct_guard H.std gap cur.old (by omega) child sub end' jump hp)

#print axioms AllRaised.direct_upper
#print axioms ZeroBridge.direct_guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

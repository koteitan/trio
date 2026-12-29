import Inverse.VaultReturnFixedPath

/-! # Matched prefixes at both ends of the last raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w : T}

structure FinalReplay (M : Mat) (x y b i a r t : Nat) (P : List T) : Prop where
  long : 1 < t
  len : x+t < b
  start : HeartMatch M x i r t
  finish : Replay M x y a (r+1) t
  link : HeartMatch M i a 1 t
  prior : ∀ u, 0 < u → u ≤ t → kids (M.take (i+u)) i =
    (kids (M.take (x+u)) x).map (sh ((valuation M).v y) ((valuation M).v i))
  bound : (kids (M.take (x+t)) x).length ≤ P.length+1
  fixed : P.map (sh ((valuation M).v y) ((valuation M).v a)) = P
  source : HighBranch M i (i+t-1)
  target : HighBranch M a (a+t-1)

theorem LastRise.replay (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w) :
    ∃ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := rise.late
  have hy : j+s < M.length := by omega
  have sm := last.path.rank.trans_lt ctx.small
  have rk' := last.smaller.trans sm
  have av := (h.rank _ last.size).1.trans rk'
  have ot := h.sub _ last.size av
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have all := last.path.move last.toVisit
  obtain ⟨r,v,f,le⟩ := last.path.replay H.std hv h g rise ctx.small
  obtain ⟨u,fin,len,link⟩ := f.move H.std hv h base sm last.toCrossing
  have ylt := f.ge.trans_lt (strict_guard h last.heart.guard last.heart.before.ne' av)
  have abs := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  obtain ⟨R,er⟩ := all.sublist
  have fixed := rise.fixed_prefix H hv ht g hz eq ot ylt abs er
    (last.tall w (by simp)).2.above
  have branch := rise.branch H.std hz
  have left := branch.first H.std (by omega) (by omega)
  have right := high_of_loss H h hh (fun nn hr => ctx.prior nn (hr.trans_le all.rank))
    rk' last.size last.heart.bottom (last.loss last.lost)
  have long := fin.toFit.long H.std left right
  have sub : Fit M (d+s) i r v := f.toFit
  have first := branch.copy H.std sub (by omega)
  have src : HighBranch M i (i+u-1) :=
    ⟨anc_between first.path _ (by omega) (by omega),fun _ hc hl => first.high _ hc (by omega)⟩
  have hi := last.heart.before.trans last.size
  exact ⟨r,u,long,by omega,fun _ hx => f.same _ (by omega),fin,link,
    fun _ hu l => f.rows _ hu (l.trans len),
    last.toVisit.bound H.std hv f (by omega) len (by omega) (by omega) base
      (h.sub _ hi ((h.rank _ hi).1.trans sm)) last.path,fixed,src,
    branch.copy H.std fin.toFit (by omega)⟩


#print axioms LastRise.replay
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

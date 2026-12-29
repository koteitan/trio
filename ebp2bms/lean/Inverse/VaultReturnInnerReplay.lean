import Inverse.VaultReturnLivePivot

/-! # Replay a nested chase from its own right root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem Crossing.replay_root (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true i < rk true n)
    (step : Crossing M rk i k a q P w) :
    ∃ t, Replay M i i a q t := by
  obtain ⟨t,fit⟩ := step.next.fit hs
  have := fit.before
  have := step.size
  have hi : i < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans hr)
  refine ⟨t,fit,step.ge,?_⟩
  intro u hu le
  rcases step.next with ⟨rfl,f,eq⟩|⟨rfl,f⟩
  · rw [f.plain_rows hs hv fit hu le,eq]
    symm
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro e he
    exact same_sh ot ((short_row hs hv hu (by have := fit.size;omega : i+u < M.length)).1 _ he).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le fit.before.le
  have ha := (h.rank _ step.size).1.trans (step.smaller.trans hr)
  exact f.rows hs hv h ha (by decide) (fun _ h' => fit.same _ (by omega))
    (by have := fit.size;omega) hu

theorem Chase.replay_root (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y < M.length) (hr : rk true y < rk true n)
    (path : Chase M rk y B i L) :
    y = i ∨ ∃ r t, Replay M y y i r t := by
  have base := h.sub _ hy ((h.rank _ hy).1.trans hr)
  induction path with
  | start => exact .inl rfl
  | move path step ih =>
    right
    rcases ih with eq|⟨r,t,v⟩
    · subst_vars
      exact ⟨_,step.toCrossing.replay_root hs hv h hr⟩
    obtain ⟨u,next,_⟩ := v.move hs hv h base (path.rank.trans_lt hr) step.toCrossing
    exact ⟨_,_,next⟩

structure InnerReplay (M : Mat) (y i a r t : Nat) : Prop where
  final : Replay M y y a (r+1) t
  start : HeartMatch M y i r t
  link : HeartMatch M i a 1 t
  prior : ∀ u, 0 < u → u ≤ t → kids (M.take (i+u)) i =
    (kids (M.take (y+u)) y).map (sh ((valuation M).v y) ((valuation M).v i))

theorem LastRise.inner_replay (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) :
    ∃ r t, InnerReplay M y i a r t := by
  have base := h.sub _ hy ((h.rank _ hy).1.trans hr)
  rcases last.path.replay_root hs hv h hy hr with rfl|⟨r,t,v⟩
  · obtain ⟨t,v⟩ := last.toCrossing.replay_root hs hv h hr
    refine ⟨0,t,v,?_,v.same,?_⟩
    · intro j _
      simp [heartCol,col_eq_entries]
    intro u hu le
    symm
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro e he
    exact same_sh base ((short_row hs hv hu
      (by have := v.size;have := v.before;omega : y+u < M.length)).1 _ he).1
  obtain ⟨u,fin,le,link⟩ := v.move hs hv h base (last.path.rank.trans_lt hr) last.toCrossing
  exact ⟨r,u,fin,fun _ hx => v.same _ (by omega),link,fun _ hu h' => v.rows _ hu (h'.trans le)⟩



theorem Chase.first_child_of_move (path : Chase M rk y B i L)
    (child : k ∈ CL M i) : y+1 ∈ children M y := by
  induction path generalizing k with
  | start => exact first_child (cl_mem_children child)
  | move _ step ih => exact ih step.child

theorem Fit.pull_high (hs : standard M) (f : Fit M y a r t) (ch : y+1 ∈ children M y)
    (right : FirstHigh M a) : 1 < t ∧ FirstHigh M y := by
  have := f.before
  have := f.size
  have := f.pos
  have := f.same.base f.pos (by omega)
  have := (mem_children right.child).2
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp right.child).2
  have := X.r1s _ _ (mem_children_iff.mp ch).2
  have := X.z2 (y+1)
  have := right.mid
  have := right.top
  have := f.depth
  have long : 1 < t := by
    by_contra! le
    obtain rfl : t = 1 := by omega
    have drop := (f.stop.resolve_left (by omega)).drop
    rw [entry_col M (a+1)] at drop
    simp only [heartCol,TRIO.collt] at drop
    split at drop <;> omega
  have mid := f.same.middle long
  have bot := e2_of_col (f.same _ long)
  change entry M 2 (a+1) = entry M 2 (y+1) at bot
  exact ⟨long,ch,by split at mid <;> omega,by omega⟩

theorem LastRise.inner_long (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r t) :
    1 < t ∧ FirstHigh M y := by
  have all := last.path.move last.toVisit
  have right := high_of_loss H h hh (fun nn sm => prev nn (sm.trans_le all.rank))
    (all.rank.trans_lt hr) last.size last.heart.bottom (last.loss last.lost)
  exact rep.final.toFit.pull_high H.std (last.path.first_child_of_move last.child) right

#print axioms LastRise.inner_long
#print axioms LastRise.inner_replay
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

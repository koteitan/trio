import Inverse.VaultReturnStrictErase

/-! # A return at the same middle level is strictly below the left output

If a later copy runs all the way to the end, it is bounded by the
old left prefix. Otherwise the strict induction hypothesis applies
to the first differing column of the new chain.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Chain.old_le (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (g : Chain M d j t) (hd : d ≤ c) (hl : c < d+t)
    (hr : rk true (shk d (j-d) c) < rk true n) :
    (valuation (M.take (d+t))).o c ≤ (valuation M).o (shk d (j-d) c) := by
  have := g.before
  have := g.size
  have := H.len
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos hd];omega] at hr ⊢
  rw [(g.sync t le_rfl u (by omega)).1]
  exact (prior_le H.std hv (by omega) (by omega : j+t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : j+u < p)).1 hr)

theorem Stage.left_strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (hc : c ∈ children M (d+s)) (path : Anc0 M c (d+t)) (hz : entry M 2 c = 0) :
    (valuation (M.take (d+t))).o (d+s) < (valuation (M.take (d+t+1))).o (d+s) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := (mem_children hc).1
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  have good := (hv (d+t+1) (by omega)).1.1
  rw [← ht]
  rcases lt_or_eq_of_le path.le with lt|eq
  · obtain ⟨A,he⟩ := last_on_path (zero_take hc hz lt) path
    apply strict_last data good (by rw [ht,he] : _ = A ++ [c])
    rw [ht]
    refine lt_of_le_of_lt (g.old_le H hv h hh (by omega) lt ?_) (ctx.zero_child h sharp hc lt hz path)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    have hm := (g.inserted (by omega : d ≤ d+s) hc lt).1
    rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,
      show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hm
    rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega]
    have cnt : Counted M (j+s) (j+u) := counted_zero (((g.same u (by omega)).2.2).symm.trans hz)
    exact ((h.rank _ (by omega : j+s < M.length)).2.1 _ hm cnt.1 cnt.2).trans ctx.small
  subst c
  apply strict_append data good (by omega)
  rw [ht]
  exact cl_snoc H.std hv hc (zero_take hc hz (by omega))

theorem Stage.peer_bound (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (path : Anc0 M (d+s) (d+t)) (hk : Immediate M (j+s) k) :
    (valuation M).o k ≤ (valuation (M.take (d+t))).o (d+s) ∨
      (valuation M).o k < (valuation (M.take (d+t+1))).o (d+s) ∧
        ∃ u, s+u = t ∧ Chain M (d+s) k u := by
  have := ctx.window.before
  have := ctx.window.size
  have := (mem_children hk.child).2
  have := ctx.within
  rcases ctx.window.advance H.std hv ctx.within hk with ⟨len,route⟩|⟨u,len,g⟩
  · have eq := (route.synced H.std hv _ le_rfl 0 (by omega)).1
    rw [Nat.add_zero,Nat.add_zero,show k+(M.length-k) = M.length by omega,List.take_length] at eq
    exact .inl (eq.symm.trans_le (prior_le H.std hv (by omega) (by omega) (by omega)))
  have cnt : Counted M (j+s) k := counted_zero hk.bottom
  have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ hk.child cnt.1 cnt.2
  have gt := sharp g g.pos hr hk.bottom (anc_between path _ (by omega) (by omega))
  rcases lt_or_eq_of_le len with lt|eq
  · exact .inl (gt.le.trans (prior_le H.std hv (by omega) (by omega) (by omega)))
  rw [Nat.add_assoc d s,eq] at gt
  exact .inr ⟨gt,u,eq,g⟩

theorem Peer.earlier (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 0) (peer : Peer M d j t s c k) :
    c = d+t ∧ EarlierStep M d j t s k := by
  apply peer.reaches.resolve_left
  apply not_le_of_gt
  rcases ctx.peer_bound H hv h sharp bad.active (peer.immediate rise.bottom) with le|⟨lt,_⟩
  · exact le.trans_lt (ctx.left_strict H hv h hh sharp rise.child rise.path hz)
  exact lt

#print axioms Stage.peer_bound
#print axioms Peer.earlier
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLowAscent

/-! # No direct child in the matched segment can return to the original middle level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem LowChild.final (hs : standard M)
    (ch : LowChild M x (x+l) c) (old : c < x+u) :
    ∃ q A, q < u ∧ LowChild M x (x+l) (x+q) ∧
      CL (M.take (x+u)) (x+l) = A ++ [x+q] := by
  have mem := zero_take ch.child (ch.zero hs ch.child le_rfl) old
  obtain ⟨A,e,ea⟩ := (nil_or_snoc _).resolve_left (List.ne_nil_of_mem mem)
  have order := cl_sorted (M.take (x+u)) (x+l)
  rw [ea] at mem order
  have ce : c ≤ e := by
    rcases List.mem_append.mp mem with h|h
    · exact ((List.pairwise_append.mp order).2.2 _ h _ List.mem_cons_self).le
    rw [List.mem_singleton.mp h]
  have he := cl_mem_children (show e ∈ CL (M.take (x+u)) (x+l) by simp [ea])
  rw [children_take,List.mem_filter] at he
  have := (mem_children he.1).1
  have : e < x+u := of_decide_eq_true he.2
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  exact ⟨q,A,by omega,⟨he.1,(child_mid hs ch.child he.1 ce).trans ch.low,ch.high⟩,ea⟩

set_option maxHeartbeats 950000 in
theorem CountedSpan.all_above (H : Data M p) (hv : Prior M)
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
    (safe : PriorSafe M)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (inner : GrandInner M (d+s) (d+t+1) a u m l) :
    ∀ e ∈ children M (d+s+l), e < d+s+u → entry M 1 (d+s) < entry M 1 e := by
  intro e he before
  by_contra! low
  have ch : LowChild M (d+s) (d+s+l) e := ⟨he,low,by omega⟩
  obtain ⟨q,A,old,lo,ea⟩ := ch.final H.std before
  have f := cnt.frame
  have g := ctx.window
  have := f.len
  have := f.size
  have := f.before
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have := g.before
  have := (mem_children lo.child).1
  obtain ⟨lc,_,_,_⟩ := cnt.tail.grands H.std f high
  have gd := le1_par1_up (le1_self (by omega)) lc.par (by omega)
  have pair := LowPair.make H.std gap f.before f.len f.size old gd lo
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := last.path.rank.trans_lt ctx.small
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have start := first_child rise.child
  have mid := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+(q+1) ≤ M.length) (by omega) start (by omega)
  have full := high_read H.std hv (by omega : d+s+(t+1-s) ≤ M.length) (by omega) start (by omega)
  rw [show d+s+(t+1-s) = d+t+1 by omega] at full
  rw [← full,← eq] at root
  have link := Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r+1)
    (fun _ h' => gap.same _ (by omega)) (by omega) (by omega) root
  have src := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path (r:=r)
    (fun _ h' => v.start _ (by omega)) (by omega) (by omega) root
  obtain ⟨_,le,abs⟩ := path.absorbs H h hh ctx.prior ctx.small rise.bottom
  obtain ⟨_,le',abs'⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  rw [eq] at link src le abs le' abs'
  have pa := h.sub _ last.size ((h.rank _ last.size).1.trans hr)
  have pi := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  have common := lc.common H.std hv lo f.source f.size (by omega) (by omega) f.before zero link pa le abs
    cnt.stable.above
  have back := lc.common H.std hv lo f.source f.size (by omega) (by omega) (by omega) zero src pi le' abs'
    (last.ge.trans_lt cnt.stable.above)
  exact cnt.no_low_tail H hv ht h hh ctx rise eq last v hz gap slot sharp safe high inner pair common back ea

def GuardedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
    GrandInner M (d+s) (d+t+1) a u m l → l+1 < u →
    entry M 1 (d+s+l) < entry M 1 (d+s+l+1) → entry M 2 (d+s+l+1) = 1 →
    (∀ e ∈ children M (d+s+l), e < d+s+u → entry M 1 (d+s) < entry M 1 e) → False

theorem complete_of_guarded (solve : GuardedCases) : Complete := by
  apply complete_of_second_high
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up top
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up top
    (cnt.all_above H hv ht h hh ctx rise eq last v hz gap slot sharp safe high inner)


#print axioms CountedSpan.all_above
#print axioms complete_of_guarded
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLocalExit

/-! # The shifted prefix is bounded at every non-bump descendant -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure Interposed (X A B : T) : Prop where
  le : X ≤ A
  upper : A ≤ B
  strict : A ≠ X → A < B

theorem interposed {X A B : T} (l : X ≤ A) (b : X ≤ B) (g : A = X ∨ A < B) :
    Interposed X A B :=
  ⟨l,g.elim (fun e => e.trans_le b) LT.lt.le,fun ne => g.resolve_left ne⟩

def BranchBounds (M : Mat) (x b a u m : Nat) : Prop :=
  ∀ e, Anc0 M (x+m) e → e < x+u → TNB (M.take (x+u)) e →
    Interposed ((valuation (M.take (x+u))).o e) ((valuation (M.take (a+u))).o (e+(a-x)))
      ((valuation (M.take b)).o e) ∧
    Interposed ((valuation (M.take (x+u))).v e) ((valuation (M.take (a+u))).v (e+(a-x)))
      ((valuation (M.take b)).v e)

set_option maxHeartbeats 900000 in
theorem CountedSpan.bounds (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F) :
    BranchBounds M (d+s) (d+t+1) a u m := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := f.inside
  have := slot.pos
  have xl : d+s+u < M.length := by omega
  have lt : d+s+u < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have take : (M.take (d+t+1)).take (d+s+u) = M.take (d+s+u) := by
    rw [List.take_take,min_eq_left v.len.le]
  have good := (hv _ xl).1.1
  have st := Sibling.take (i:=d+s+u) H.std
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have z' : entry (M.take (d+s+u)) 2 (d+s) = 0 := by rw [entry_take M 2 (by omega),zero]
  have child : d+s+m ∈ children (M.take (d+s+u)) (d+s) := by
    rw [children_take,List.mem_filter];exact ⟨f.left,decide_eq_true (by omega)⟩
  have root : (valuation (M.take (d+s+u))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s) := by
    obtain ⟨A,ea⟩ := slot.left
    rw [← take] at ea ⊢
    exact (extend (Sibling.take H.std) (prior_part hv _) lt.le ea).choose_spec.2.2.symm
  obtain ⟨mid,top⟩ := f.source.high _ f.left (by omega)
  have open' : topped (M.take (d+s+u)) (d+s+m) ≠ true := by
    intro bad
    exact cnt.stable.left (Walk.empty (sInvXJ_std st.1 st.2).1.toSInv (mem_children child).2 bad)
  have all := last.path.move last.toVisit
  have ab := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  have oa := h.sub _ last.size ((h.rank _ last.size).1.trans (all.rank.trans_lt ctx.small))
  have fix := fixed_index st (prior_part hv _) good z' child
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) open' oa (by rw [root];exact f.lt)
    (by rw [root,← eq];exact ab) (by rw [cnt.stable.short];exact cnt.stable.above)
  have branch : HighBranch (M.take (d+s+u)) (d+s) (d+s+u-1) := by
    apply HighBranch.take _ (by omega)
    exact ⟨anc_between f.source.path _ (by omega) (by omega),fun _ hc l => f.source.high _ hc (by omega)⟩
  intro e path old nb
  have xe := (mem_children f.left).1.trans_le path.le
  have el : e < (M.take (d+s+u)).length := by rw [List.length_take];omega
  have lo := prior_le H.std hv old f.len.le f.size
  have lv := prior_v_le H.std hv old f.len.le f.size
  by_cases gd : TRIO.le1 (M.take (d+s+u)) (d+s) e
  case neg =>
    obtain ⟨o,w⟩ := f.link.low _ xe el gd
    rw [o,w]
    exact ⟨interposed le_rfl lo (.inl rfl),interposed le_rfl lv (.inl rfl)⟩
  obtain ⟨o,w'⟩ := f.link.high _ xe el gd
  have high := guard_high st good gd xe
  have ov := good.ot_v _ ((mem_children child).1.trans (mem_children child).2)
  rw [root] at high ov
  rw [o,w']
  have pair := control_local (Sibling.take H.std) (prior_part hv _) (hv _ f.size).1.1 lt
    (by rw [take];exact branch : HighBranch _ (d+s) (d+s+u-1))
    (by rw [take,List.length_take];omega) (by rw [take];exact z')
    (by rw [take];exact child : d+s+m ∈ children _ _) oa (by rw [take,root];exact f.lt)
    (by rw [take];exact fix) (by
      rw [take,root]
      intro z ex move
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans ex.span.1)
      exact lt_of_not_ge (cnt.no_moving H hv ht h hh ctx rise eq last v gap slot ex move))
    (by rw [take];exact anc0_to_take path old : Anc0 _ _ e) (by rwa [take]) (by rwa [take])
  unfold ShiftGrows IndexGrows at pair
  rw [take,root] at pair
  exact ⟨interposed (le_sh ov oa f.lt.le (good.ot_o _ el)) lo pair.1,
    interposed (le_shf_self ov oa f.lt.le (good.ot_v _ el) high.le) lv (pair.2 high)⟩


#print axioms CountedSpan.bounds
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

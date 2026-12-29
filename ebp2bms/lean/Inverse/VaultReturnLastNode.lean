import Inverse.VaultReturnLowerNode

/-! # At the last zero node only a high pivot or a change of output remains -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

theorem last_bounded {R : Nat → Prop} (init : R i) (size : ∀ j, R j → j < u) :
    ∃ j, R j ∧ ∀ k, j < k → ¬ R k := by
  suffices ∀ N i, u ≤ i+N → R i → ∃ j, R j ∧ ∀ k, j < k → ¬ R k from
    this u i (by omega) init
  intro N
  induction N with
  | zero => intro i hi h;have := size _ h;omega
  | succ N ih =>
    intro i hi h
    by_cases ex : ∃ k, i < k ∧ R k
    · obtain ⟨k,lt,hk⟩ := ex
      exact ih k (by omega) hk
    exact ⟨i,h,fun k lt hk => ex ⟨k,lt,hk⟩⟩

def LastNodeCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
  Anc0 M (d+s+m) (d+s+u) →
  ∀ z', AllRaised M rk (d+s) (d+t+1) i a u m l z' →
    HighBranch M (d+s+z') (d+s+u) →
    (∀ e, LowerChoice M (d+s) (d+t+1) i a u z' e → False) →
    ( (∃ Q e, HighPivot M rk (a+z') (kids (M.take (d+t+1)) (d+s+z')) Q e ∧
          succ ((valuation M).v (a+z')) < lev e) ∨
      (∃ q, RisingCall M rk (d+s) (d+t+1) a u n z' q ∧
        ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) ∧
        RisingOutput M rk (d+s) (d+t+1) a u n z' q)) → False

theorem complete_of_last_node (solve : LastNodeCases) : Complete := by
  apply complete_of_active_raised
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on start origin
  obtain ⟨j',cur,stop⟩ := last_bounded
    (R:=ZeroNode M rk (d+s) (d+t+1) i a u m l) (u:=u) origin.toZeroNode (fun _ pt => pt.old)
  have raised : AllRaised M rk (d+s) (d+t+1) i a u m l j' := by
    by_cases found : ∃ e ∈ children M (d+s+j'), e < d+s+u ∧ entry M 2 e = 0
    · obtain ⟨e,ch,old,zero⟩ := found
      have low : ZeroChild M (d+s+j') e := ⟨ch,cur.left.here,zero⟩
      obtain ⟨q,A,earlier,final,ea⟩ := low.final H.std old
      have := (mem_children final.child).1
      exact (stop q (by omega) (cur.next H hv ht h hh ctx rise eq last v hz gap slot cnt sharp safe high final earlier ea)).elim
    obtain ⟨more,on,br,back⟩ :=
      (cur.toZeroTrack.resolve H hv ht h hh ctx rise eq last v hz gap slot cnt sharp cur.links).resolve_left cur.fail
    refine ⟨cur,more,on,br,back,?_⟩
    intro e ch old
    have ne : entry M 2 e ≠ 0 := fun eq => found ⟨_,ch,old,eq⟩
    have up := lt_of_not_ge (fun le => ne (flat_zero H.std cur.left.here le ch))
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.z2 e
    have := X.r1s _ _ (mem_children_iff.mp ch).2
    exact ⟨by omega,by omega⟩


  have br := raised.branch H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on safe
  have no : ∀ e, LowerChoice M (d+s) (d+t+1) i a u j' e → False :=
    fun e step => stop e step.late (raised.lower_node H hv ht h hh ctx rise eq last v hz gap slot cnt sharp step)
  apply solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on j' raised br no
  by_cases win : Outrun (kids (M.take (d+t+1)) (d+s+j')) (kids M (a+j'))
  · exact .inl (cur.toZeroTrack.pivot H hv safe h hh raised.target cnt.frame.size ctx.prior
      ctx.lower sharp ctx.small (last.path.move last.toVisit).rank win)
  have deep := fun leaf => win (raised.direct_win H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on br leaf)
  obtain ⟨q,pt⟩ := raised.active_call H hv ht h hh ctx rise eq last v gap slot cnt br deep win
  rcases raised.split_call H hv ht h hh ctx rise eq last v gap slot cnt pt with index|out
  · obtain ⟨y,e,f⟩ := raised.choose_bump H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index win
    have := gap.size
    have := last.heart.before
    exact (no _ (f.lower_choice H.std hv cnt.frame v.start (by omega) raised pt)).elim
  exact .inr ⟨q,pt,win,out⟩


#print axioms complete_of_last_node
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

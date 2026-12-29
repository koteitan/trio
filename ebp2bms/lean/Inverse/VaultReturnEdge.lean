import Inverse.VaultReturnOutput

/-! # Two inductions for the sibling part of the correspondence

The outer induction bounds the subscript of a later sibling. The
inner induction compares individual calls across a raw difference,
using the left prefix that ends just after it. Forward references
out of that prefix call the outer induction at a smaller rank.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree
variable {M : Mat} {d i j p n s t r : Nat} {rk : Bool → Nat → Nat}

/-- The two sources of a comparison. A subscript comparison is
requested only after the high and flat cases have been removed. -/
inductive Source (M : Mat) (p n : Nat) (d j : Nat) : Bool → Prop
  | sub (i : Nat) (nn : Neighbors M i d j) (old : j < p)
      (change : ChgX M p false j) (top : topped (M.take p) j = true)
      (growth : (valuation (M.take p)).v j < (valuation M).v j)
      (left : ¬ High M d) (right : ¬ High M j)
      (fl : Front M d) (fr : Front M j) (same : EqBlock M d j 3) :
      Source M p n d j false
  | out (A C : List Nat) (he : CL M n = A ++ d::j::C) (old : j < p)
      (last : C.length ≤ 1) (mem : j ∈ CL (M.take p) n)
      (change : ChgX M p true j) (growth : (valuation (M.take p)).o j < (valuation M).o j)
      (same : col M d = col M j) (eq : (valuation M).v d = (valuation M).v j)
      (back : upg M j ≠ some (j+1)) (nonempty : CL M j ≠ [])
      (obstacle : Divergence.Obstacle ((valuation M).v j)
        (Divergence.kids M d) (Divergence.kids M j)) :
      Source M p n d j true

variable {b : Bool}

theorem Source.siblings (src : Source M p n d j b) :
    ∃ i, d ∈ children M i ∧ j ∈ children M i := by
  cases src with
  | sub i nn => exact ⟨i,nn.left,nn.right⟩
  | out A C he =>
    exact ⟨n,cl_mem_children (by simp [he] : d ∈ CL M n),
      cl_mem_children (by simp [he] : j ∈ CL M n)⟩

theorem Source.length (src : Source M p n d j b) (g : Gap M d j t) :
    (if b then 1 else 3) ≤ t := by
  cases src with
  | sub _ _ _ _ _ _ _ _ _ _ same => exact g.lower same
  | out _ _ _ _ _ _ _ _ same =>
    change 1 ≤ t
    apply g.lower
    intro u hu
    obtain rfl : u = 0 := by omega
    exact same

structure Context (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (d j t s : Nat) (call : Bool) : Prop where
  gap : Gap M d j t
  source : ∃ b, Source M p n d j b ∧ rk call (j+s) ≤ rk b j ∧ rk b j < rk true n
  within : s < t
  previous : Before M p rk (rk call (j+s))
  inside : Inside M d j t rk (rk call (j+s))

structure Tests (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) : Prop where
  weight : ∀ d j t s, Context M p n rk d j t s false →
    entry M 1 (j+s) ≠ 0 → entry M 2 (j+s) = 1 → New M (j+s) (j+t) →
    (valuation (M.take (j+t))).v (j+s) < (valuation M).v (j+s) →
    Paid M d j t false s
  children : ∀ d j t s, Context M p n rk d j t s true →
    (valuation (M.take (j+t))).o (j+s) < (valuation M).o (j+s) →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
    Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
      (Divergence.kids (M.take (d+t+1)) (d+s)) (Divergence.kids M (j+s)) →
    Paid M d j t true s

theorem at_cut (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (test : Tests M p n rk)
    (src : Source M p n d j b) (g : Gap M d j t)
    (hr : rk b j < rk true n) (prev : Before M p rk (rk b j)) :
    Paid M d j t b 0 := by
  obtain ⟨i,hd,hj⟩ := src.siblings
  suffices ∀ r, r ≤ rk b j + 1 → Inside M d j t rk r by
    exact this _ le_rfl b 0 (by have := src.length g;split at this <;> omega) (by simp)
  intro r
  induction r with
  | zero => intro _ _ _ _ h;omega
  | succ r ih =>
    intro hle call s hst hs
    have ctx : Context M p n rk d j t s call := by
      refine ⟨g,⟨b,src,by omega,hr⟩,hst,?_,?_⟩
      · intro _ _ _ nn hlt
        exact prev nn (by omega)
      · intro mode u hu hlt
        exact ih (by omega) mode _ hu (by omega)
    cases call with
    | false => exact sub H hv h g hd hj hst (by omega) ctx.previous ctx.inside (test.weight _ _ _ _ ctx)
    | true => exact out H hv h hh g hd hj hst (by omega) ctx.inside (test.children _ _ _ _ ctx)

theorem before (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (test : Tests M p n rk) : Before M p rk (rk true n) := by
  suffices ∀ r, r ≤ rk true n → Before M p rk r by
    intro a b c nn hr
    exact this _ le_rfl nn hr
  intro r
  induction r with
  | zero => intro _ _ _ _ hr;omega
  | succ r ih =>
    intro hr i d j nn hlt
    have prev : Before M p rk (rk false j) := by
      intro a b c neighbors small
      exact ih (by omega) neighbors (by omega)
    by_contra! hfail
    obtain ⟨hj,hn⟩ := crossing H hv nn hfail
    have h' := nn.old hj
    have hg := (ht i d j h'.left h'.right h'.lt h'.next h'.same h'.above h'.last).trans_lt hfail
    have hc : ChgX M p false j := by
      by_contra he
      exact hg.ne ((H.agree hj).2 he).symm
    have I := H.inv
    have top := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hj
    apply hfail.not_ge
    by_cases link : Link M d j
    · exact linked H h hh prev nn hj (by omega) link
    have low : ¬ High M d := fun hd => link (high_links H.std nn hd)
    rcases flat_or_front H nn hj hc hn with done|⟨fl,fr,le,_⟩
    · exact block_bound H h nn hj (by omega) done
    rcases lt_or_eq_of_le le with lt|eq
    · exact block_bound H h nn hj (by omega) (drop_bound H h hh prev nn hj (by omega) fl low lt)
    have he := first_three H.std nn fl fr low eq
    have src : Source M p n d j false :=
      .sub i nn hj hc top.1 hg low (fun hu => low (high_left H.std nn hu)) fl fr he
    obtain ⟨t,g⟩ := gap H.std nn.left nn.right nn.lt hn
    have := g.size
    have := g.before
    have := H.len
    have hle : (valuation M).v j ≤ (valuation (M.take (d+t+1))).v d :=
      at_cut H hv h hh test src g (by omega) prev
    exact hle.trans (prior_v_le H.std hv (by omega) (by omega) (by omega))

theorem suffice (H : Data M p) (hv : Prior M)
    (htw : Twins (M.take p) (valuation (M.take p))) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (test : Tests M p n rk) :
    Rise M p rk n ∧ HardTies M p n := by
  have early : Before M p rk (rk true n) := by
    intro _ _ _ nn hr
    exact Cut.before H hv htw h hh test nn hr
  constructor
  · intro i d j nn _ hr _ _ _ _
    exact early nn hr
  intro A d j C he hj hC hp hc hu hcol heq hn hne hd bad y w hy hw
  have hdc : d ∈ CL M n := by simp [he]
  have hjc : j ∈ CL M n := by simp [he]
  have hlt := (sib_order (cl_sorted _ _) he).2 j List.mem_cons_self
  obtain ⟨t,g⟩ := gap H.std (cl_mem_children hdc) (cl_mem_children hjc) hlt hd
  have src : Source M p n d j true :=
    .out A C he hj hC hp hc hu hcol heq hn hne bad
  have cnt : Counted M n j := of_decide_eq_true (List.mem_filter.mp hjc).2
  have hr := (h.rank n h.size).2.1 j (cl_mem_children hjc) cnt.1 cnt.2
  have prev : Before M p rk (rk true j) := by
    intro _ _ _ nn hsmall
    exact early nn (hsmall.trans hr)
  have bound : (valuation M).o j ≤ (valuation (M.take (d+t+1))).o d :=
    at_cut H hv h hh test src g hr prev
  have := g.size
  have := H.len
  have hg := bound.trans (prior_le H.std hv (by omega) (by omega : d+t+1 ≤ p) (by omega))
  rw [← (H.agree (by omega : d < p)).1 (H.unchanged (H.old hdc hjc hlt) hp hlt),hy,hw] at hg
  exact le_of_not_gt (fun hgt => hg.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨heq,hgt⟩)))

def Checks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
    Tests M p n rk ∧ HardReturns M p n rk

theorem complete (checks : Checks) : Complete := by
  apply Ranked.complete
  intro M p H hv ht rk n h hh
  obtain ⟨test,ret⟩ := checks M p H hv ht rk n h hh
  obtain ⟨rise,ties⟩ := suffice H hv ht h hh test
  exact ⟨rise,ties,ret⟩

#print axioms at_cut
#print axioms before
#print axioms suffice
#print axioms complete
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

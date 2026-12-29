import Inverse.VaultReturnSibling
import Ytosk.V3DropRel

/-! # Compare two rows of counted outputs at the first unequal summand

An arbitrary common prefix is evaluated once. At the next position,
the principal term on the left bounds every smaller term on the right.
We also check the argument of each term that can rewrite the prefix.
Either tail can contain further rewrites.
-/
namespace Ytosk.Inverse.Extension.Walk
open T Forest V3Main.SeedPF ACpF AT0
open Principal (standard)
variable {M : Mat} {p i j d : Nat} {rk : Bool → Nat → Nat}
variable {a b s y w t u v : T} {P L R : List T}

namespace Divergence

/-- Every summand of the left step is at least the left child. -/
theorem floor (hw : isOT (psi w t z) = true) :
    ∀ q ∈ summands (step a b w t z), psi w t z ≤ q := by
  unfold step
  split
  · exact H_summands_ge hw
  exact add_summands_ge b

/-- Adding a small term preserves a strict inequality even if the
current value is an exact initial segment of the upper bound. -/
theorem add_below {x W : T} (h : x < W) (hs : ∀ q ∈ summands W, psi s y z < q) :
    add x (psi s y z) < W := by
  obtain ⟨B,X,hx,_,he⟩ := add_prefix s y x
  rw [he]
  rw [hx] at h
  exact app_lt_of_lt ((le_app_self B X).trans_lt h) hs

theorem rewrite_below {W : T} (ho : isOT (psi s y z) = true)
    (hs : ∀ q ∈ summands W, psi s y z < q) (hy : y < W) : H s y < W := by
  rw [H_eq ho]
  let q := psi (succ s) z z
  have hf : (split y q).1 ≤ y :=
    (le_app_self (split y q).1 (split y q).2).trans_eq (split_app q y)
  split
  · rw [app_z_right]; exact hf.trans_lt hy
  exact app_lt_of_lt (hf.trans_lt hy) hs

/-- In the equal-subscript case, a trigger on the right also triggers
on the left. Its argument is therefore already below the left step. -/
theorem same_level (hw : isOT (psi w t z) = true) (h : psi w y z < psi w t z)
    (hb : b < y) (ha : a ≤ w) : y < step a b w t z := by
  have hyt := ((psi_lt_psi_z_iff.mp h).resolve_left (lt_irrefl _)).2
  have ht : psi a z z < psi w t z := by
    rcases ha.lt_or_eq with hlt|rfl
    · exact psi_lt_psi_z_iff.mpr (.inl hlt)
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,((z_le _).trans_lt hb).trans hyt⟩)
  rw [step,if_pos ⟨hb.trans hyt,ht⟩]
  exact hyt.trans_le (le_H hw)

/-- A separate test is needed only for a strictly smaller subscript. -/
def Below (a b w t : T) (R : List T) :=
  ∀ s y, psi s y z ∈ R → psi s y z < psi w t z ∧
    (b < y → a ≤ s → s < w → y < step a b w t z)

theorem smaller (hw : isOT (psi w t z) = true) (h : Below a b w t R)
    (hs : ∀ x ∈ R, Single x) : spArg a b (sumN R) < step a b w t z := by
  let W := step a b w t z
  have run : ∀ X B, (∀ q ∈ summands X, q ∈ R) → b ≤ B → B < W → spArg a B X < W := by
    intro X
    induction X with
    | z => exact fun _ _ _ hlt => hlt
    | psi s y c _ _ ih =>
      intro B hm hb hlt
      have hx := hm (psi s y z) (by simp [summands])
      have ho := (hs _ hx).1
      obtain ⟨ht,hy⟩ := h s y hx
      have lower (q) (hq : q ∈ summands W) := ht.trans_le (floor hw q hq)
      rw [spArg_cons]
      apply ih _ (fun q hq => hm q (by simp [summands,hq])) (hb.trans (le_step ho))
      unfold step
      split
      · rename_i trig
        have ha := le_of_not_gt (not_lt_of_trig trig.2)
        have hby : b < y := hb.trans_lt trig.1
        apply rewrite_below ho lower
        rcases psi_lt_psi_z_iff.mp ht with hl|⟨rfl,_⟩
        · exact hy hby ha hl
        exact same_level hw ht hby ha
      exact add_below hlt lower
  exact run _ _ (summands_sumN_sub hs) le_rfl ((lt_add_principal w t b).trans_le (AT0.add_le_step hw))

theorem larger (hs : ∀ x ∈ psi w t z :: L, Single x)
    (hp : (psi w t z :: L).Pairwise (fun u v => v ≤ u)) :
    step a b w t z ≤ spArg a b (sumN (psi w t z :: L)) := by
  rw [sumN_cons_dec hs hp,app_psi,app_z,spArg_cons,step_rest _ _ _ _ (sumN L) z]
  exact spArg_ge _ _ (isOT_sumN _ (fun x hx => (hs _ (List.mem_cons_of_mem _ hx)).1))

def Row (L : List T) := (∀ x ∈ L, Single x) ∧ L.Pairwise (fun u v => v ≤ u)

theorem row_append (h : Row (P ++ R)) :
    Row R ∧ spArg a z (sumN (P ++ R)) = spArg a (spArg a z (sumN P)) (sumN R) :=
  ⟨⟨fun _ hx => h.1 _ (List.mem_append_right _ hx),(List.pairwise_append.mp h.2).2.1⟩,
    by rw [sumN_append_dec h.1 h.2,spArg_app]⟩

/-- A certificate uses the actual common prefix of child outputs. -/
def Split (a : T) (L R : List T) :=
  ∃ P l r w t, L = P ++ psi w t z :: l ∧ R = P ++ r ∧
    Below a (spArg a z (sumN P)) w t r

theorem compare (hl : Row L) (hr : Row R) (h : Split a L R) :
    spArg a z (sumN R) < spArg a z (sumN L) := by
  obtain ⟨P,l,r,w,t,rfl,rfl,hb⟩ := h
  obtain ⟨hr',er⟩ := row_append (a:=a) hr
  obtain ⟨hl',el⟩ := row_append (a:=a) hl
  rw [er,el]
  exact (smaller (hl'.1 _ List.mem_cons_self).1 hb hr'.1).trans_le (larger hl'.1 hl'.2)

/-- Only the first unmatched output must be compared directly. Later
outputs already occur in decreasing order. Their arguments may still
rewrite the running sum. -/
theorem of_first {x : T} (hr : Row (x :: R)) (hx : x < psi w t z)
    (hy : ∀ s y, psi s y z ∈ x::R → b < y → a ≤ s → s < w → y < step a b w t z) :
    Below a b w t (x :: R) := by
  intro s y hm
  refine ⟨?_,hy _ _ hm⟩
  rcases List.mem_cons.mp hm with he|hm
  · exact he.symm ▸ hx
  exact ((List.pairwise_cons.mp hr.2).1 _ hm).trans_lt hx

/-- A comparison of children determined entirely below the two roots.
The first alternative includes equality of the lists. -/
def Ordered (a : T) (L R : List T) :=
  (∃ tail, L = R ++ tail) ∨ Split a L R

theorem ordered_le (hl : Row L) (hr : Row R) (h : Ordered a L R) :
    spArg a z (sumN R) ≤ spArg a z (sumN L) := by
  rcases h with ⟨tail,rfl⟩|h
  · obtain ⟨ht,he⟩ := row_append (a:=a) hl
    rw [he]
    exact spArg_ge _ _ (isOT_sumN _ (fun _ hx => (ht.1 _ hx).1))
  exact (compare hl hr h).le

/-- If a comparison fails, identify the obstruction after equal outputs:
the left list ended first, the right output was larger, or a right
argument reached the left bound while a rewrite was possible. -/
inductive Obstacle (a : T) (L R : List T) : Prop
  | short (P r : List T) (x : T) (left : L = P) (right : R = P ++ x :: r)
  | larger (P l r : List T) (x k : T) (left : L = P ++ k :: l)
      (right : R = P ++ x :: r) (gt : k < x)
  | rewrite (P l r : List T) (x w t s y : T) (left : L = P ++ psi w t z :: l)
      (right : R = P ++ x :: r) (lt : x < psi w t z) (term : psi s y z ∈ x :: r)
      (trigger : spArg a z (sumN P) < y) (sub : a ≤ s) (lower : s < w)
      (big : step a (spArg a z (sumN P)) w t z ≤ y)

theorem first_difference (L R : List T) :
    (∃ tail, L = R ++ tail) ∨
    (∃ tail x, R = L ++ x :: tail) ∨
    ∃ P l r k x, L = P ++ k :: l ∧ R = P ++ x :: r ∧ k ≠ x := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => exact .inl ⟨[],rfl⟩
    | cons x r => exact .inr (.inl ⟨r,x,rfl⟩)
  | cons k l ih =>
    cases R with
    | nil => exact .inl ⟨_,rfl⟩
    | cons x r =>
      by_cases he : k = x
      · subst x
        rcases ih r with ⟨t,rfl⟩|⟨t,u,rfl⟩|⟨P,L',R',a,b,rfl,rfl,hn⟩
        · exact .inl ⟨t,rfl⟩
        · exact .inr (.inl ⟨t,u,rfl⟩)
        · exact .inr (.inr ⟨k::P,L',R',a,b,rfl,rfl,hn⟩)
      exact .inr (.inr ⟨[],l,r,k,x,rfl,rfl,he⟩)

theorem classify (hl : Row L) (hr : Row R) : Ordered a L R ∨ Obstacle a L R := by
  rcases first_difference L R with h|⟨r,x,he⟩|⟨P,l,r,k,x,el,er,hn⟩
  · exact .inl (.inl h)
  · exact .inr (.short L r x rfl he)
  rcases lt_or_gt_of_ne hn with h|h
  · exact .inr (.larger P l r x k el er h)
  have hl' := hl
  have hr' := hr
  rw [el] at hl'
  rw [er] at hr'
  obtain ⟨_,w,t,he⟩ := hl'.1 k (by simp)
  subst k
  by_cases hh : ∀ s y, psi s y z ∈ x::r → spArg a z (sumN P) < y → a ≤ s → s < w →
      y < step a (spArg a z (sumN P)) w t z
  · exact .inl (.inr ⟨P,l,x::r,w,t,el,er,
      of_first (row_append (a:=a) hr').1 h hh⟩)
  push Not at hh
  obtain ⟨s,y,hm,hb,hs,hlow,hy⟩ := hh
  exact .inr (.rewrite P l r x w t s y el er h hm hb hs hlow hy)

def kids (M : Mat) (d : Nat) := (CL M d).map (valuation M).o

theorem kid_row (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (hd : d ∈ CL M i) :
    Row (kids M d) ∧ (valuation M).o d =
      psi ((valuation M).v d) (spArg ((valuation M).v d) z (sumN (kids M d))) z := by
  have hc := cl_mem_children hd
  have hl := (mem_children hc).2
  have ht : Counted M i d := of_decide_eq_true (List.mem_filter.mp hd).2
  have lt := (h.rank i h.size).2.1 d hc ht.1 ht.2
  obtain ⟨ho,hs⟩ := output h hh hl lt
  refine ⟨⟨?_,hh d hl lt⟩,ho⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  exact hs _ hu

theorem tied_le (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hv : (valuation M).v d = (valuation M).v j)
    (ho : Ordered ((valuation M).v j) (kids M d) (kids M j)) :
    (valuation M).o j ≤ (valuation M).o d := by
  obtain ⟨hl,el⟩ := kid_row h hh hd
  obtain ⟨hr,er⟩ := kid_row h hh hj
  rw [el,er,hv]
  exact psi_le_psi_arg (ordered_le hl hr ho)

end Divergence

open Divergence

variable {k : Nat}

/-- The same comparison applies to a returning subtree and the row of
the original root in the matrix before its last column was appended. -/
theorem return_le (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (hj : j ∈ CL (M.take p) i)
    (hk : k < M.length) (hl : rk true k < rk true i) (he : (valuation M).v k = (valuation M).v i)
    (ho : Divergence.Ordered ((valuation M).v i) (kids (M.take p) i) (kids M k)) :
    (valuation M).o k ≤ (valuation (M.take p)).o i := by
  have hs := Sibling.take (i:=p) H.std
  have hc := consistent hs.1 hs.2
  obtain ⟨hij,hjp⟩ := mem_children (cl_mem_children hj)
  have hip := hij.trans hjp
  have eq : (valuation M).v i = (valuation (M.take p)).v i := by
    rw [lenT H.len] at hjp
    apply (H.agree (hij.trans hjp)).2
    intro hchg
    have I := H.inv
    exact ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hchg).1 rfl
      (hij.trans hjp)).2.1 j (cl_mem_children hj) (of_decide_eq_true (List.mem_filter.mp hj).2)
  obtain ⟨hout,hsing⟩ := output h hh hk hl
  have hr : Row (kids M k) := by
    refine ⟨?_,hh k hk hl⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact hsing _ hu
  rw [hout,o_cl_eq hc H.pre hip,he,← eq]
  exact psi_le_psi_arg (ordered_le (cl_vals hc H.pre hip) hr ho)

def HardTies (M : Mat) (p i : Nat) :=
  ∀ A d j C, CL M i = A ++ d::j::C → j < p → C.length ≤ 1 → j ∈ CL (M.take p) i →
    ChgX M p true j → (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j →
    (valuation M).v d = (valuation M).v j → upg M j ≠ some (j+1) → CL M j ≠ [] →
    ¬ EqBlock M d j (M.length-j) →
    Obstacle ((valuation M).v j) (kids M d) (kids M j) →
    ∀ y w, (valuation M).o j = psi ((valuation M).v j) y z →
      (valuation M).o d = psi ((valuation M).v d) w z → y ≤ w


theorem ties_of_obstacles (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (cases : HardTies M p i) : OtherTies M p i := by
  intro A d j C he hj hC hp hc hu hcol heq hn hne hr y w hy hw
  have hd : d ∈ CL M i := by simp [he]
  have hj' : j ∈ CL M i := by simp [he]
  rcases classify (a:=(valuation M).v j) (kid_row h hh hd).1 (kid_row h hh hj').1 with ok|bad
  · have ho := tied_le h hh hd hj' heq ok
    rw [hy,hw] at ho
    exact le_of_not_gt (fun hlt => ho.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨heq,hlt⟩)))
  exact cases A d j C he hj hC hp hc hu hcol heq hn hne hr bad y w hy hw

def HardReturns (M : Mat) (p i : Nat) (rk : Bool → Nat → Nat) :=
  ∀ (A : List Nat) j d k y w, CL (M.take p) i = A ++ [j] → (valuation (M.take p)).o j < (valuation M).o j →
    (valuation M).v i < (valuation M).v j → Reentry M i j d k → rk true k < rk true i →
    (valuation M).v k = (valuation M).v i → CL M k ≠ [] →
    (valuation M).o j = psi ((valuation M).v j) y z →
    (valuation M).o k = psi ((valuation M).v i) w z →
    (valuation M).o j < w → y < w →
    add (t2B ((valuation M).v i) (valuation M) A) (Om ((valuation M).v j)) < w →
    ¬ Matched M i k →
    ¬ SmallerAfter (t2B ((valuation M).v i) (valuation M) A) ((valuation M).v j) y w →
    ¬ AfterRewrite (t2B ((valuation M).v i) (valuation M) A) ((valuation M).v j) y w →
    Obstacle ((valuation M).v i) (kids (M.take p) i) (kids M k) →
    (valuation M).o k ≤ (valuation (M.take p)).o i


theorem returns_of_obstacles (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (cases : HardReturns M p i rk) : OtherReturns M p i rk := by
  intro A j d k y w he hu hr hk hl hvk hem hy ho hjw hyw hBw ha hc hd
  have hj : j ∈ CL (M.take p) i := by simp [he]
  have hs := Sibling.take (i:=p) H.std
  obtain ⟨hij,hjp⟩ := mem_children (cl_mem_children hj)
  have left : Row (kids (M.take p) i) := cl_vals (consistent hs.1 hs.2) H.pre (hij.trans hjp)
  have hkm := (mem_children hk.2.1).2
  have right : Row (kids M k) := by
    refine ⟨?_,hh k hkm hl⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact (output h hh hkm hl).2 _ hu
  rcases classify (a:=(valuation M).v i) left right with ok|bad
  · exact return_le H h hh hj hkm hl hvk ok
  exact cases A j d k y w he hu hr hk hl hvk hem hy ho hjw hyw hBw ha hc hd bad

def DifferenceChecks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  OtherTwins M p ∧ ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i →
    HardTies M p i ∧ HardReturns M p i rk

theorem complete_of_difference_checks (checks : DifferenceChecks) : Complete := by
  apply complete_of_sibling_checks
  intro M p H hv ht
  obtain ⟨tw,rest⟩ := checks M p H hv ht
  refine ⟨tw,?_⟩
  intro rk i h hh
  obtain ⟨a,b⟩ := rest rk i h hh
  exact ⟨ties_of_obstacles h hh a,returns_of_obstacles H h hh b⟩

#print axioms Divergence.compare
#print axioms Divergence.classify
#print axioms Divergence.tied_le
#print axioms return_le
#print axioms complete_of_difference_checks

end Ytosk.Inverse.Extension.Walk

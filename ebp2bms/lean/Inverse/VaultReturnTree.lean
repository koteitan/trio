import Inverse.VaultSeedReduction
import Inverse.VaultTruncateApply
import Ytosk.V3ReturnTree
import Ytosk.V3ReturnShift

/-! # First returns compared with a fixed prefix

The prefix is regular by induction on length. No regularity of the full
matrix is needed in the comparison of its old child with the prefix.
-/
namespace Ytosk.Inverse.Extension.Walk
open T Forest V3Main.SeedPF ACpF AT0 ReturnTree
open Principal (standard)
variable {M : Mat} {p i j k d : Nat} {rk : Bool → Nat → Nat} {x y : T} {A C : List Nat}

theorem Reentry.first (h : Reentry M i j d k) : First M i k := by
  obtain ⟨hg,hk,hl,q,hq,_,ha,_⟩ := h
  exact first_of_guard hg.1 hg.2 ((mem_children hq).1.trans_le ha.le).ne' hk hl

/-- An old child whose value increased was the last counted child in the prefix. -/
theorem last_before (H : Data M p) (he : CL M i = A ++ j::C)
    (hj : j ∈ CL (M.take p) i) (hu : (valuation (M.take p)).o j < (valuation M).o j) :
    CL (M.take p) i = A ++ [j] := by
  obtain ⟨_,_,R,hR⟩ := same H he hj
  cases R with
  | nil => exact hR
  | cons a L =>
    have ha : a ∈ CL (M.take p) i := by simp [hR]
    have hjp := (mem_children (cl_mem_children hj)).2
    rw [lenT H.len] at hjp
    have lt := (sib_order (cl_sorted _ _) hR).2 a List.mem_cons_self
    exact (hu.ne ((H.agree hjp).1 (H.unchanged hj ha lt)).symm).elim

theorem prefix_limit (H : Data M p) (h : Ready M (valuation M) rk i)
    (he : CL M i = A ++ j::C) (hj : j ∈ CL (M.take p) i)
    (hu : (valuation (M.take p)).o j < (valuation M).o j)
    (hy : (valuation M).o j = psi ((valuation M).v j) y z) :
    (valuation (M.take p)).o i ≤ psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z := by
  have hs := Sibling.take (i:=p) H.std
  have hc := consistent hs.1 hs.2
  have hg := H.pre
  obtain ⟨hij,hjp⟩ := mem_children (cl_mem_children hj)
  have hip := hij.trans hjp
  obtain ⟨b,hb⟩ := o_psi_sub hc hjp
  have hot := (h.child (show j ∈ CL M i by simp [he])).2.2
  have hm := move H he hj hot hu.le hb hy
  have ho := o_last_form hc hip (hg.ot_v _ hip) (last_before H he hj hu)
    (fun _ hh => single_o hc hg (mem_children (cl_mem_children hh)).2) (cl_vals hc hg hip).2 hb
  rw [ho]
  have hv := (same H he hj).1
  rw [hv] at hm ⊢
  exact le_psi_arg hm

theorem Reentry.aligned (hs : standard M) (h : Reentry M i j d k)
    (hz : entry M 1 i = 0) (ha : Aligned M i k (M.length-k)) :
    (valuation M).o k = (valuation (M.take (M.length-(k-i)))).o i := by
  have hb := Sibling.take (i:=M.length-(k-i)) hs
  have hd := (mem_children h.2.1).1
  exact aligned_eq hs.1 hs.2 h.first.path (h.1.1.le.trans_lt hd) hz
    (mem_children h.2.1).2 ha (consistent hs.1 hs.2) (consistent hb.1 hb.2)

/-- Only proper prefixes are assumed valid. This is the length induction
hypothesis, not an assumption about the matrix currently being proved. -/
def Prior (M : Mat) := ∀ n, n < M.length → Valid (M.take n)

theorem prior_le (hs : standard M) (hv : Prior M) {u : Nat}
    (hi : i < u) (hu : u ≤ p) (hp : p < M.length) :
    (valuation (M.take u)).o i ≤ (valuation (M.take p)).o i := by
  induction p, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ p h ih =>
    have he : (M.take (p+1)).take p = M.take p := by
      rw [List.take_take, min_eq_left (by omega)]
    have ht : Truncation.Outputs ((M.take (p+1)).take p) := by
      rw [he]
      exact (hv p (by omega)).1.1.ot_o
    have hl : p+1 = (M.take (p+1)).length := by rw [List.length_take]; omega
    have hh := (Truncation.erase (Sibling.take hs) hl (hv _ hp).1.1 ht).2 i (by omega)
    rw [he] at hh
    exact (ih (by omega)).trans hh.1

/-- A matching subtree can end strictly before the last column.
Only its rightmost subscript must agree with the cut. -/
def Matched (M : Mat) (i k : Nat) :=
  entry M 1 i = 0 ∧ ∃ t, Ends M k t ∧
    (valuation M).v t = (valuation (M.take (t+1))).v t ∧ Aligned M i k (t+1-k)

theorem Reentry.match_end (h : Reentry M i j d k)
    (hz : entry M 1 i = 0) (ha : Aligned M i k (M.length-k)) : Matched M i k := by
  have hk := (mem_children h.2.1).2
  have hs := aligned_shift h.first.path (h.1.1.le.trans_lt (mem_children h.2.1).1)
    hz (by omega) (by omega) ha
  have ht : M.length-1+1 = M.length := by omega
  have hlast := hs.left.tree (M.length-1-k) (by omega)
  rw [show k+(M.length-1-k) = M.length-1 by omega] at hlast
  refine ⟨hz,M.length-1,⟨hlast,by omega,?_⟩,?_,?_⟩
  · intro hb
    have := anc0_lt_len hb (by omega)
    omega
  · rw [ht,List.take_length]
  · rwa [ht]

theorem matched_le (H : Data M p) (hv : Prior M) (h : Reentry M i j d k) (hm : Matched M i k) :
    (valuation M).o k ≤ (valuation (M.take p)).o i := by
  obtain ⟨hz,t,b,ht,ha⟩ := hm
  have hik := h.1.1.le.trans_lt (mem_children h.2.1).1
  have hkt := b.last.le
  have htm := b.size
  have hl := H.len
  have hk : entry M 1 k = 0 := by have := h.first.low;omega
  have hs := Sibling.take (i:=t+1) H.std
  have hc := consistent hs.1 hs.2
  have hh : (M.take (t+1)).length = t+1 := by rw [List.length_take];omega
  have he := same_prefix H.std.1 H.std.2 hs.1 hs.2 (no_external hk)
    (no_external (by rw [entry_take M 1 (by omega : k < t+1),hk])) b b.prefix
    (by rw [List.take_take,min_self]) (consistent H.std.1 H.std.2) hc
    (fun _ hlt => by omega) ht (x:=k) le_rfl hkt
  have hpath : Anc0 (M.take (t+1)) i k :=
    (anc0_congr_le (B:=t) (fun _ h => par_take M 0 _ (by omega : _ < t+1)) hkt).mpr h.first.path
  have hh' : Aligned (M.take (t+1)) i k (t+1-k) := by
    intro u hu
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 1 (by omega),entry_take M 1 (by omega),
      entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact ha u hu
  rw [he.1,aligned_eq hs.1 hs.2 hpath hik (by rw [entry_take _ _ (by omega),hz]) (by omega)
    (by rw [hh];exact hh') hc (consistent (Sibling.take hs).1 (Sibling.take hs).2)]
  rw [hh,List.take_take,min_eq_left (by omega)]
  exact prior_le H.std hv (by omega) (by omega) (by omega)

/-- With a raised subscript the new argument dominates both the value
and the argument of j, regardless of the accumulated prefix. -/
theorem raised_bounds {a B s : T} (hs : a < s) (hot : isOT (psi s y z) = true) :
    psi s y z ≤ step a B s y z ∧ y ≤ step a B s y z := by
  refine ⟨(le_add_left_self hot B).trans (AT0.add_le_step hot),?_⟩
  rcases lt_or_ge B y with h|h
  · have hh : psi a z z < psi s y z := psi_lt_psi_z_iff.mpr (.inl hs)
    rw [step,if_pos ⟨h,hh⟩]
    exact le_H hot
  exact h.trans (le_step hot)

/-- After the common initial summands, matching subscripts reduce the
comparison to the two inner arguments. The remaining tail is arbitrary. -/
def SmallerAfter (B s y w : T) : Prop :=
  ∃ u tail, w = app B (psi s u tail) ∧ u < y

theorem SmallerAfter.lt_step {B a s w : T} (hp : SmallerAfter B s y w)
    (hot : isOT (psi s y z) = true) : w < step a B s y z := by
  obtain ⟨u,tail,rfl,hu⟩ := hp
  apply lt_of_lt_of_le _ (AT0.add_le_step hot)
  induction B with
  | z => exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hu⟩)
  | psi b c d _ _ ih =>
    simp only [app,add]
    split
    · rename_i he
      change psi b c z < psi s y z at he
      exact psi_lt_psi_z_iff.mpr (psi_lt_psi_z_iff.mp he)
    · exact T.psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ih⟩))

/-- A rewrite can retain the high summands of y in place of B.
A nonempty low part is essential here, since it contributes the last psi. -/
def AfterRewrite (B s y w : T) : Prop :=
  B < y ∧ (split y (Om (succ s))).2 ≠ z ∧
    SmallerAfter (split y (Om (succ s))).1 s y w

theorem AfterRewrite.lt_step {B a s w : T} (hp : AfterRewrite B s y w)
    (hs : a < s) (hot : isOT (psi s y z) = true) : w < step a B s y z := by
  obtain ⟨hy,hl,u,tail,rfl,hu⟩ := hp
  have hh : psi a z z < psi s y z := psi_lt_psi_z_iff.mpr (.inl hs)
  unfold Om at hl ⊢
  rw [step,if_pos ⟨hy,hh⟩,H_eq hot,if_neg hl]
  exact app_lt_app_left _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hu⟩))

/-- A remaining comparison is between two ordinary column evaluations.
The root of the returning subtree must itself have a counted child. -/
def OtherReturns (M : Mat) (p i : Nat) (rk : Bool → Nat → Nat) :=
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
    (valuation M).o k ≤ (valuation (M.take p)).o i

theorem bound_of_prefix (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (hb : OtherReturns M p i rk) : ReturnBound M p i rk := by
  rintro A j y ⟨C,he,_⟩ hj hu hr hy d k hk hl hvk
  by_cases hem : CL M k = []
  · have ho := (output h hh (mem_children hk.2.1).2 hl).1
    rw [ho,hem,hvk]
    exact le_psi_arg (z_le _)
  have ho := (output h hh (mem_children hk.2.1).2 hl).1
  rw [hvk] at ho
  have hot := (h.child (show j ∈ CL M i by simp [he])).2.2
  rw [hy] at hot
  obtain ⟨hjD,hyD⟩ := raised_bounds (B:=t2B ((valuation M).v i) (valuation M) A) hr hot
  let w := t2B ((valuation M).v i) (valuation M) (CL M k)
  rcases le_or_gt w ((valuation M).o j) with hw|hjw
  · rw [hy] at hw
    rw [ho]
    exact le_psi_arg (hw.trans hjD)
  rcases le_or_gt w y with hw|hyw
  · rw [ho]
    exact le_psi_arg (hw.trans hyD)
  let B := t2B ((valuation M).v i) (valuation M) A
  rcases le_or_gt w (add B (Om ((valuation M).v j))) with hw|hBw
  · rw [ho]
    exact le_psi_arg (hw.trans ((add_le_add_left B (le_psi_arg (z_le _))).trans
      (AT0.add_le_step hot)))
  by_cases hc : SmallerAfter B ((valuation M).v j) y w
  · rw [ho]
    exact le_psi_arg (hc.lt_step hot).le
  by_cases hd : AfterRewrite B ((valuation M).v j) y w
  · rw [ho]
    exact le_psi_arg (hd.lt_step hr hot).le
  apply le_trans _ (prefix_limit H h he hj hu hy)
  by_cases ha : Matched M i k
  · exact matched_le H hv hk ha
  exact hb A j d k y w (last_before H he hj hu) hu hr hk hl hvk hem hy ho hjw hyw hBw ha hc hd

def PrefixChecks := ∀ M p, standard M → p+1 = M.length → Prior M →
  ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i →
    Ties M p i ∧ OtherReturns M p i rk

theorem prefix_holds (ht : Matching) (checks : PrefixChecks)
    (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk i) :
    Holds M (valuation M) i := by
  suffices ∀ n j, rk true j = n → Ready M (valuation M) rk j → Holds M (valuation M) j from
    this _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj h'
    have hh : Earlier M (valuation M) rk j := by
      intro d hd hl
      exact (ih _ (hl.trans_eq hj) d rfl ⟨h'.cons,h'.rank,hd,
        fun e he hlt => h'.sub e he (hlt.trans hl),fun e he hlt => h'.out e he (hlt.trans hl)⟩).1
    obtain ⟨hp,hb⟩ := checks M p H.std H.len hv rk j h' hh
    have tw := ht M H.std
    exact holds H h' (hv _ (by have := H.len;omega)) hh (pairs H h' hh tw hp)
      (clear_of_returns H h' hh tw (bound_of_prefix H hv h' hh hb))

theorem valid_of_prefix_checks (ht : Matching) (checks : PrefixChecks) (hs : standard M) : Valid M := by
  suffices ∀ n N, standard N → N.length = n → Valid N from this _ _ hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN hn
    have hv : Prior N := by
      intro l hl
      exact ih l (by omega) _ (Sibling.take hN) (by rw [List.length_take];omega)
    cases n with
    | zero =>
      exact ⟨⟨⟨fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩,
        fun i hi => by omega⟩,fun i => outside (by omega)⟩
    | succ p =>
      have H : Data N p := ⟨hN,hn.symm,(hv p (by omega)).1.1⟩
      obtain ⟨r,hr⟩ := rk_std hN.1 hN.2
      have hc := consistent hN.1 hN.2
      have hg := ready_induction hc hr (fun _ h => parent h (prefix_holds ht checks H hv h))
      refine ⟨hg,fun j => ?_⟩
      by_cases hj : j < N.length
      · exact prefix_holds ht checks H hv (rk:=r) ⟨hc,hr,hj,
          fun d hd _ => hg.1.ot_v _ hd,fun d hd _ => hg.1.ot_o _ hd⟩
      exact outside hj

theorem complete_of_prefix_checks (ht : Matching) (checks : PrefixChecks) : Complete :=
  Vault.Sweep.complete_of_order ht (fun _ hs => (valid_of_prefix_checks ht checks hs).1.1)

#print axioms Reentry.aligned
#print axioms SmallerAfter.lt_step
#print axioms AfterRewrite.lt_step
#print axioms matched_le
#print axioms prefix_limit
#print axioms bound_of_prefix
#print axioms complete_of_prefix_checks
end Ytosk.Inverse.Extension.Walk

import Inverse.VaultReturnPastLast

/-! # The output call at any bottom-zero descendant has smaller rank -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem bottom_path (path : ColPath M (true,i) (false,j)) (bot : entry M 2 j = 0) :
    ColPath M (true,i) (true,j) := by
  cases path with
  | tail prev e =>
    cases e with
    | uncounted => exact prev
    | upgrade _ _ _ up =>
      obtain ⟨_,_,_,eq,_⟩ := upg_spec up
      have := e2_of_col eq
      omega

theorem bottom_rank (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (ch : c ∈ CL M i) (path : Anc0 M c j) (size : j < M.length) (bot : entry M 2 j = 0) :
    rk true j < rk true i := by
  have st := Sibling.take (i:=j+1) hs
  have past : EndAt (M.take (j+1)) c j := by
    refine ⟨path.le,fun k lo hi => anc0_to_take (anc_between path _ lo hi) (by omega),?_⟩
    exact not_anc_out (by rw [List.length_take];omega)
      (by have := path.le;rw [List.length_take];omega)
  have zero : entry (M.take (j+1)) 2 j = 0 := by rw [entry_take _ _ (by omega),bot]
  rcases colReach_of_endAt (sInvXJ_std st.1 st.2).1 past (by rw [List.length_take];omega)
    with h|⟨_,_,_,eq,_⟩
  · have mem := cl_mem_children ch
    have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp ch).2
    have hi := (mem_children mem).1.trans (mem_children mem).2
    exact (path_rank (prefix_rk hs hv hr size) (bottom_path h zero)).trans_lt
      ((hr _ hi).2.1 _ mem cnt.1 cnt.2)
  have := e2_of_col eq
  omega

theorem PastNode.rank (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (pt : PastNode M x u m l) (same : HeartMatch M x i r u)
    (size : i+u ≤ M.length) (seen : i+m ∈ CL M i) (bot : entry M 2 (x+l) = 0) :
    rk true (i+l) < rk true i := by
  have := pt.old
  have := pt.path.le
  exact bottom_rank hs hv hr seen
    ((same.ancestor pt.old.le (by omega : m ≤ l) (same.depth pt.old)).mp pt.path)
    (by omega) ((e2_of_col (same l pt.old)).trans bot)



def PastStop (M : Mat) (rk : Bool → Nat → Nat) (x b a u m l : Nat) : Prop :=
  PastNode M x u m l ∧ entry M 2 (x+l) = 0 ∧
    ((u = l+1 ∧ LowSpan M rk x b a u l) ∨
      (ExitPoint M x (x+m) (x+l) ∧ upg M (x+l) = some (x+l+1) ∧
        IndexSlot M rk x b a u (l+1)))

theorem PastNode.stop (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (fit : Fit M x a r u) (zero : entry M 2 a = 0)
    (hr : rk true a < rk true n) (off : ¬ Anc0 M (x+m) (x+u))
    {mode : Bool} (growth : PastChange M rk x b a u l n mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastStop M rk x b a u m q := by
  have := f.gap.size
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    cases mode with
    | true =>
      obtain ⟨q,b,next,change,lt⟩ := pt.output_step H hv h hh f bound growth
      exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have nonempty : CL (M.take (a+u)) (a+m) ≠ [] := by
            have := f.before
            have pair := f.link.cl _ (by omega : x < x+m) (by rw [List.length_take];omega)
            rw [show x+m+(a-x)=a+m by omega] at pair
            simp [pair,f.seen]
          have gain : (valuation (M.take (a+u))).v (a+m) < (valuation M).v (a+m) := growth.gain
          exact gain.ne (index_fixed H.std hv f.gap.size.le nonempty).symm
        obtain ⟨q,next,change,lt⟩ := pt.bump_step H hv h hh f bound growth ne (by omega)
        exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨_,_,nb,change,lt⟩ := pt.forward H hv h f growth bot old
          have next : PastNode M x u m (l+1) := ⟨sub,old,fun path => off (sub.trans path),nb⟩
          exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
        exact ⟨l,pt,bot,.inr (pt.outside H hv h f bound growth bot small old sub)⟩
      exact ⟨l,pt,bot,.inl ⟨end'.symm,pt.last_low H hv h hh f growth bot fit zero
        (pt.rank H.std hv h.rank f.gap.same f.gap.size.le f.right bot) hr off end'.symm⟩⟩

#print axioms PastNode.stop
#print axioms PastNode.rank
#print axioms bottom_rank
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLowSpan

/-! # Match all strict middle ancestors across a low segment -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T} {l : Nat}

theorem guard_read (hs : standard M) (hv : Prior M) (g : TRIO.le1 M i j)
    (lt : i < j) (jl : j < u) (ul : u ≤ M.length) :
    (valuation (M.take u)).v i = (valuation M).v i := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨k,hp,hg⟩ := le1_par1_down g lt.ne'
    have kj := par_lt _ _ _ _ hp
    rcases (row_one hg).le.lt_or_eq with l|rfl
    · exact ih k kj hg l (by omega)
    exact read_prefix hs hv jl lt ul (.inl (by rw [par_take M 1 _ jl,hp]))

def StrictTransfer (M : Mat) (d j t : Nat) :=
  ∀ {s i}, s < t → TRIO.le1 M i (d+s) → i < d+s →
    ∃ k, TRIO.le1 M k (j+s) ∧ entry M 1 k = entry M 1 i ∧
      (valuation M).v k = (valuation M).v i

theorem StrictTransfer.parents (hs : standard M) (tr : StrictTransfer M d j t)
    (g : Aligned M d j t) (before : d < j) (size : j+t ≤ M.length) (hl : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) = vOpt (valuation M) (par M 1 (d+s)) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := (g s hl).2.1
  by_cases z : entry M 1 (d+s) = 0
  · have nil (i) (hz : entry M 1 i = 0) : par M 1 i = none := by
      cases h : par M 1 i with
      | none => rfl
      | some k => have := par1_entry_lt h;omega
    rw [nil _ z,nil (j+s) (by omega)]
  obtain ⟨i,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s))
  have lt := par_lt _ _ _ _ hp
  obtain ⟨k,hk,mid,val⟩ := tr hl (le1_par1_up (le1_self (by omega)) hp (by omega)) lt
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  rw [hp,par_of_window hs (by omega) hk (by omega)]
  exact val

set_option maxHeartbeats 700000 in
theorem LowSpan.transfer (hs : standard M) (hv : Prior M) (f : LowSpan M rk x b a u l)
    (gap : HeartGap M x a r u) (before : x < a) (br : HighBranch M x (b-1))
    (len : x+u < b) (guard : GuardTransfer M x a)
    (map : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U) :
    StrictTransfer M (x+l) (a+l) (u-l) := by
  intro s i hl gd lt
  rw [Nat.add_assoc] at gd lt ⊢
  have := f.old
  have := f.late
  have size := gap.size
  have sub : l+s < u := by omega
  have low := unguarded (by omega : x < x+l) f.low (f.paths gap (by omega) sub).1
  have hx := anc_between br.path (x+(l+s)) (by omega) (by omega)
  have ha : Anc0 M a (a+(l+s)) := (gap.same.ancestor sub.le (Nat.zero_le _) (gap.same.depth sub)).mp hx
  have path := row_one gd
  have win := (le1_window gd.2.1 path).mp gd
  by_cases ix : i < x
  · have prev := earlier_path hx path ix.le
    have gi := (le1_window (by omega : x < M.length) prev).mpr
      (fun _ ht ht' hn => win _ ht (ht'.trans hx) hn)
    obtain ⟨k,hk,mid,val⟩ := guard _ gi
    have ka := row_one hk
    refine ⟨k,(le1_window (by omega) (ka.trans ha)).mpr ?_,mid,val⟩
    intro j hj h' ne
    rcases anc0_total h' ha with old|later
    · exact (le1_window hk.2.1 ka).mp hk j hj old ne
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le later.le
    have := h'.le
    have p := (gap.same.ancestor sub.le (by omega : q ≤ l+s) (gap.same.depth sub)).mpr h'
    have := win _ (prev.trans (anc_between hx _ (by omega) p.le)) p (by omega)
    have := gap.same.middle (by omega : q < u)
    omega
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ix)
  have ql : q < l+s := by omega
  have pos : 0 < q := Nat.pos_of_ne_zero (by intro e;subst q;exact low gd)
  have ng : ¬ TRIO.le1 M x (x+q) := by
    intro yes
    apply low
    apply (le1_window gd.2.1 hx).mpr
    intro j hj h' ne
    rcases anc0_total h' path with old|later
    · exact (le1_window yes.2.1 (row_one yes)).mp yes j hj old ne
    by_cases eq : j = x+q
    · subst j
      exact (le1_window yes.2.1 (row_one yes)).mp yes _ hj (.refl _) ne
    exact ((le1_window yes.2.1 (row_one yes)).mp yes _ (row_one yes) (.refl _) (by omega)).trans
      (win j later h' eq)
  have mid := gap.same.middle (by omega : q < u)
  rw [if_neg ng,Nat.add_zero] at mid
  have pa := (gap.same.ancestor sub.le ql.le (gap.same.depth sub)).mp path
  have gr : TRIO.le1 M (a+q) (a+(l+s)) := by
    apply (le1_window (by omega) pa).mpr
    intro j hj h' ne
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by have := hj.le;omega : a ≤ j)
    have := hj.le
    have := h'.le
    have p := (gap.same.ancestor sub.le (by omega : z ≤ l+s) (gap.same.depth sub)).mpr h'
    have := win _ (anc_between path _ (by omega) p.le) p (by omega)
    have := gap.same.middle (by omega : z < u)
    omega
  refine ⟨_,gr,mid,?_⟩
  have tok := (map.low (x+q) (by omega) (by rw [List.length_take];omega)
    (by rw [take_guard (by omega) (by omega)];exact ng)).2
  rw [show x+q+(a-x) = a+q by omega,
    guard_read hs hv gr (by omega) (by omega) size.le,
    guard_read hs hv gd lt (by omega) (by omega)] at tok
  exact tok


#print axioms StrictTransfer.parents
#print axioms LowSpan.transfer
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

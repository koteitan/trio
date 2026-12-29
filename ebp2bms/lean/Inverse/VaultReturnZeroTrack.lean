import Inverse.VaultReturnZeroBridge

/-! # A comparison path through arbitrary bottom-zero children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure ZeroTrack (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l : Nat) : Prop where
  path : Anc0 M (x+m) (x+l)
  old : l < u
  smaller : rk true (a+l) < rk true a
  rank : rk true (i+l) < rk true i
  suffixPath : SuffixPath M a u m l
  low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)
  left : ZeroAbove M x (x+l)
  right : ZeroAbove M a (a+l)
  source : ZeroAbove M i (i+l)
  mem : ∃ q, x+l ∈ CL (M.take b) q
  prev : ∃ q, a+l ∈ CL (M.take (a+u)) q

def ZeroLinks (M : Mat) (x b i a l : Nat) :=
  entry M 1 x+1 < entry M 1 (x+l) →
    ZeroBridge M x b a (x+l) (a+l) ∧ ZeroBridge M x b i (x+l) (i+l)

theorem ZeroTrack.inside (pt : ZeroTrack M rk x b i a u m l)
    (gap : HeartGap M x a r u) (lt : l+1 < u) (path : Anc0 M (x+m) (x+l+1)) :
    Anc0 M (x+l) (x+l+1) := by
  have := pt.path.le
  have rp := (gap.same.ancestor lt.le (by omega : m ≤ l+1) (gap.same.depth lt)).mp path
  exact (gap.same.ancestor lt.le (by omega : l ≤ l+1) (gap.same.depth lt)).mpr
    (pt.suffixPath _ (by omega) (by omega) rp)


theorem ZeroTrack.level (hs : standard M) (pt : ZeroTrack M rk x b i a u m l)
    (eq : entry M 1 (x+l) = entry M 1 x+1) : LevelTrack M rk x b a u m l :=
  ⟨⟨pt.path,par_of_window hs pt.left.guard.2.1 pt.left.guard eq,pt.old,pt.smaller⟩,
   pt.left.here,pt.right.here,pt.suffixPath,pt.low,pt.high,pt.change⟩

theorem ZeroTrack.deep (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (f : StableFrame M x b a r u m) (pt : ZeroTrack M rk x b i a u m l)
    (br : ZeroBridge M x b a (x+l) (a+l))
    (up : entry M 1 x+1 < entry M 1 (x+l)) : Anc0 M (x+m) (x+l+1) := by
  have := f.gap.size
  have := pt.old
  have := br.offset
  by_contra bad
  have gain := pt.change.resolve_left (fun ha => bad
    (pt.path.trans (anc_between ha _ (by omega) (by omega))))
  have right : ¬ Anc0 M (a+l) (a+l+1) := by
    intro ha
    apply bad
    apply pt.path.trans
    rcases (show l+1 ≤ u by omega).eq_or_lt with e|lt
    · subst u;exact high_ancestor f.gap pt.old ha
    exact (f.gap.same.ancestor lt.le (by omega : l ≤ l+1) (f.gap.same.depth lt)).mpr ha
  have eq := plain H.std hv f.gap.size.le (by omega : a+l < a+u) pt.right.here
    (pt.right.no_jump H.std (by omega))
  have st := Sibling.take (i:=a+u) H.std
  have hl : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have em : CL (M.take (a+u)) (a+l) = [] := children_nil_next (fun ha => right (anc0_of_take ha))
  rw [(output h hh (by omega) (pt.smaller.trans hr)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.gap.size).1.1 hl,eq,em,children_nil_next right] at gain
  exact (lt_irrefl _ gain).elim


set_option maxHeartbeats 850000 in
theorem CountedSpan.zero_path_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (old : z' < u) (path : Anc0 M (d+s+m) (d+s+z'))
    (leaf : d+s+u ∈ children M (d+s+z')) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+z')) (low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')) :
    ∃ b, TRIO.le1 M b (a+z') ∧ b < a+z' ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have f := cnt.frame
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := slot.pos
  have := path.le
  have := f.before
  have := f.len
  have := f.size
  have := gap.size
  have := v.finish.depth
  have gd := pt.left.guard
  have := pt.offset
  have := pt.right.high
  have lt : a < a+z' := by omega
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := gap.same.depth old
  have := gap.same.base gap.pos (by omega)
  have := anc0_e0_lt (row_one gd) (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  by_cases inner : entry M 1 (d+s)+1 < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have ll := (mem_children leaf).2
    have lq := par_lt _ _ _ _ hp
    have gq := guard_below leaf (le1_par1_up (le1_self (lq.trans ll)) hp ll) lq.ne
    obtain ⟨b,gb,eb,eqb⟩ := pt.copy q gq (by omega)
    have := (row_one gb).le
    rw [read_prefix H.std hv f.len lq f.size.le (.inl (by rw [par_take M 1 _ f.len,hp]))] at eqb
    exact ⟨b,gb,this.lt_of_ne (by intro e;subst b;omega),by split at dr <;> omega,
      eqb.symm.trans_lt (strict_ancestor H.std hv f.len f.size hp)⟩
  suffices ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) by
    obtain ⟨b,g,mid,gt⟩ := this
    exact ⟨b,guard_comp g pt.right.guard,(row_one g).le.trans_lt lt,mid,gt⟩
  by_cases less : entry M 1 (a+u) < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp leaf).2
    have qx := earlier_of_guard gd qm (by omega)
    have big := strict_ancestor H.std hv f.len f.size hp
    have ll := (mem_children leaf).2
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have src := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((row_one gd).trans (anc0_of_child leaf))) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ src
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+u) := by
    by_contra ng
    rw [if_neg ng] at dr
    omega
  have gt := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have par := par_of_window H.std (mem_children leaf).2 guard (by omega)
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+u) := ⟨f.left,path.trans (anc0_of_child leaf),par,bot⟩
  apply cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot
    (depth:=entry M 0 (d+s+u)-entry M 0 (d+s)) (by omega) (by omega) ex (by omega)



theorem zero_path_direct (hs : standard M) (f : ZeroBridge M x b a (x+l) (a+l))
    (gap : HeartGap M x a r u) (old : l < u)
    (leaf : x+u ∈ children M (x+l)) (bot : entry M 2 (x+u) = 0) (peer : a+u ∈ children M (a+l)) :
    entry M 1 (a+u) ≤ entry M 1 (a+l) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp peer).2
  have := X.r1s _ _ (mem_children_iff.mp leaf).2
  have := gap.same.depth old
  have := f.offset
  have := (mem_children leaf).2
  have := gap.same.base gap.pos (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  split at dr <;> omega


#print axioms ZeroTrack.deep
#print axioms CountedSpan.zero_path_guard
#print axioms zero_path_direct
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLevelEnd

/-! # When the branch continues, the middle parent determines the subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem ExitPoint.jump (hs : standard M) (f : ExitPoint M i c u) (hz : entry M 2 i = 0)
    (mid : entry M 1 c = entry M 1 i+1) (top : entry M 2 c = 1)
    (len : u+1 < M.length) (path : Anc0 M c (u+1)) : upg M u = some c := by
  have := (mem_children f.child).1
  have := f.path.le
  have bot := f.bot
  have ne : c ≠ u := by rintro rfl;omega
  have par := f.par
  have X := (sInvXJ_std hs.1 hs.2).1
  have eq := T0H10Core.par1_row_eq_succ X.r1s par
  have := anc0_e0_lt path (by omega)
  have := X.r0p _ _ (mem_children_iff.mp f.child).2
  exact upg_of_anc_target (by omega) (by omega) bot par
    (par1_of_child (mem_children_iff.mp f.child).2 (by omega))
    (by rw [entry_col M c,X.r0p _ _ (mem_children_iff.mp f.child).2,top,hz,mid];simp [eq]) f.path ne (by omega)

theorem LevelTrack.copy (hs : standard M) (pt : LevelTrack M rk x b a u m l)
    (same : HeartMatch M x i r u) (xl : x+u ≤ M.length) (il : i+u ≤ M.length)
    (child : i+m ∈ children M i) : ExitPoint M i (i+m) (i+l) := by
  have := pt.old
  have := pt.path.le
  have gd := le1_par1_up (le1_self (by omega)) pt.parent (by omega)
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s pt.parent
  have := same.base (by omega) (by omega)
  refine ⟨child,(same.ancestor pt.old.le (by omega) (same.depth pt.old)).mp pt.path,?_,
    (e2_of_col (same _ pt.old)).trans pt.zero⟩
  apply par_of_window hs (by omega) ((same.guarded pt.old (by omega) (by omega)).mp gd)
  rw [same.middle pt.old,if_pos gd];omega

theorem LevelTrack.inside (pt : LevelTrack M rk x b a u m l)
    (gap : HeartGap M x a r u) (lt : l+1 < u) (path : Anc0 M (x+m) (x+l+1)) :
    Anc0 M (x+l) (x+l+1) := by
  have := pt.path.le
  have rp := (gap.same.ancestor lt.le (by omega : m ≤ l+1) (gap.same.depth lt)).mp path
  exact (gap.same.ancestor lt.le (by omega : l ≤ l+1) (gap.same.depth lt)).mpr
    (pt.suffixPath _ (by omega) (by omega) rp)

theorem LevelTrack.equal_sub (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (zero : entry M 2 x = 0)
    (f : StableFrame M x b a r u m) (pt : LevelTrack M rk x b a u m l)
    (deep : Anc0 M (x+m) (x+l+1))
    (upper : (valuation M).v (a+l) ≤ (valuation (M.take b)).v (x+m)) :
    (valuation (M.take b)).v (x+l) = (valuation (M.take b)).v (x+m) ∧
    (valuation M).v (a+l) = (valuation (M.take b)).v (x+l) := by
  have := f.len
  have := f.size
  have := f.gap.size
  have := pt.old
  have := pt.path.le
  have ex : ExitPoint M x (x+m) (x+l) := ⟨f.left,pt.path,pt.parent,pt.zero⟩
  obtain ⟨mid,top⟩ := f.source.high _ f.left (by omega)
  have sub := left_jump H.std hv f.size (by omega) (ex.jump H.std zero mid top (by omega) deep)
  have st := Sibling.take (i:=b) H.std
  have lower := lev_le_of_le pt.high
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+l < (M.take b).length),(output h hh (by omega) (pt.smaller.trans hr)).1,lev_psi,lev_psi] at lower
  exact ⟨sub,(upper.trans_eq sub.symm).antisymm lower⟩

theorem end_plain_at (hs : standard M) (g : Fit M x a r (l+1))
    (gap : HeartGap M x a r (l+1)) (left : x+l+1 ∈ children M x)
    (zero : entry M 2 a = 0) (par : Ytosk.par M 1 (a+l) = some a) :
    upg M (a+l) = none := by
  cases e : upg M (a+l) with
  | none => rfl
  | some j =>
    obtain ⟨i,hp,hq,col',cases⟩ := upg_spec e
    rw [par] at hp
    obtain rfl := Option.some.inj hp
    rcases cases with rfl|⟨ha,hb⟩
    · have := gap.size
      have child : a+(l+1) ∈ children M a := mem_children_iff.mpr
        ⟨gap.size,par0_of_upgshape hq (e0_of_col col')⟩
      exact ((g.direct_drop hs gap left (anc0_of_child child)).2
        ⟨par1_entry_lt hq,(e2_of_col col').trans (by rw [zero])⟩).elim
    have less := upg_climb_e0 e (by omega)
    rw [show a+l+1 = a+l+1 by omega] at less
    have := e0_of_col col'
    have := g.depth
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have drop := gap.drop
    rw [entry_col M (a+(l+1))] at drop
    simp only [heartCol,TRIO.collt,← Nat.add_assoc] at drop
    omega


theorem LevelTrack.next_path (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (fit : Fit M x a r u) (zero : entry M 2 a = 0)
    (f : StableFrame M x b a r u m) (pt : LevelTrack M rk x b a u m l)
    (eq : u = l+1) : Anc0 M (x+m) (x+l+1) := by
  subst u
  have := f.len
  have := f.size
  have := f.gap.size
  have := pt.path.le
  have := (mem_children f.left).1
  by_contra bad
  have child := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega)) (by omega) bad
  have hp := pt.toLevelPoint.parent_right H.std f
  have path := (f.gap.same.ancestor pt.old.le (by omega : m ≤ l) (f.gap.same.depth pt.old)).mp pt.path
  have off : ¬ Anc0 M (x+m) (x+(l+1)) :=
    not_anc_sib f.left child (by omega)
  have right : ¬ Anc0 M (a+l) (a+l+1) :=
    fun h => off (high_ancestor f.gap f.inside (path.trans h))
  have gain := pt.change.resolve_left (fun h => off (pt.path.trans h))
  have no := end_plain_at H.std fit f.gap child zero hp
  have eq := plain H.std hv f.gap.size.le (by omega : a+l < a+(l+1)) pt.bot no
  have st := Sibling.take (i:=a+(l+1)) H.std
  have hl : a+l < (M.take (a+(l+1))).length := by rw [List.length_take];omega
  have em : CL (M.take (a+(l+1))) (a+l) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children he)
    rw [List.length_take] at le;omega
  have sm := pt.smaller.trans hr
  rw [(output h hh (by omega) sm).1,o_cl_eq (consistent st.1 st.2) (hv _ f.gap.size).1.1 hl,
    eq,em,children_nil_next right] at gain
  exact (lt_irrefl _ gain).elim




#print axioms LevelTrack.next_path
#print axioms LevelTrack.equal_sub
#print axioms LevelTrack.copy
#print axioms LevelTrack.inside
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

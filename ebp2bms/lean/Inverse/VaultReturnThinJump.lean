import Inverse.VaultReturnThinTrack

/-! # The subscript at a return to the lowest positive middle level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem ExitPoint.upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (zero : entry M 2 i = 0) (child : c ∈ CL M i)
    (mid : entry M 1 c = entry M 1 i+1)
    (ex : ExitPoint M i c u) (ul : u < M.length) (small : rk true u < rk true i) :
    (valuation M).v u ≤ (valuation M).v c := by
  have ch := cl_mem_children child
  have hz := ex.bot
  have par := ex.par
  have same := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s par
  have ci := (mem_children ch).1
  have cl := (mem_children ch).2
  have hi := ci.trans cl
  have rc := rank_at_child h child
  have ru := (h.rank _ ul).1.trans small
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  cases hu : upg M u with
  | none =>
    have lt := strict_guard h (le1_par1_up (le1_self hi) hp cl) ci.ne'
      ((h.rank _ cl).1.trans (rc.trans hr))
    have ot := h.sub _ hi ((h.rank _ hi).1.trans hr)
    rw [(h.cons _ ul).2,vRhs,if_neg (by omega),if_pos hz,par,hu]
    change sf (add ((valuation M).v i) one) ≤ _
    rw [add_one_eq_succ ot,sf_ot (isOT_succ ot)]
    exact succ_le_of_lt lt
  | some k =>
    rw [upgraded h ul (ru.trans hr) (by omega) hz hu]
    obtain ⟨j,hp',hk,col',alt⟩ := upg_spec hu
    rw [par] at hp'
    obtain rfl := Option.some.inj hp'
    have kl := (upg_lt ul hu)
    have kc : k ∈ children M i := mem_children_iff.mpr ⟨kl,par0_of_upgshape hk (e0_of_col col')⟩
    rcases alt with rfl|⟨path,_⟩
    · have rj := (((h.rank _ ul).2.2 (by omega)).2.1 hz _ hu).trans ru
      have ready : Ready M (valuation M) rk i :=
        ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
      exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
        (fun _ hx sm => hh _ hx (sm.trans hr)) ch kc (by have := ex.path.le;omega)
        (par1_entry_lt hk) ((e2_of_col col').trans (by rw [zero])) ((h.rank _ cl).1.trans rc) rj
    have eq := anc0_eq_of_e0 path ex.path
      ((e0_of_col col').trans (X.r0p _ _ (mem_children_iff.mp ch).2).symm)
    rw [eq]

theorem ThinTrack.inside (pt : ThinTrack M rk x b i a u m l)
    (gap : HeartGap M x a r u) (lt : l+1 < u) (path : Anc0 M (x+m) (x+l+1)) :
    Anc0 M (x+l) (x+l+1) := by
  have := pt.path.le
  have rp := (gap.same.ancestor lt.le (by omega : m ≤ l+1) (gap.same.depth lt)).mp path
  exact (gap.same.ancestor lt.le (by omega : l ≤ l+1) (gap.same.depth lt)).mpr
    (pt.suffixPath _ (by omega) (by omega) rp)


theorem ThinTrack.level (hs : standard M) (pt : ThinTrack M rk x b i a u m l)
    (eq : entry M 1 (x+l) = entry M 1 x+1) : LevelTrack M rk x b a u m l :=
  ⟨⟨pt.path,par_of_window hs pt.left.guard.2.1 pt.left.guard eq,pt.old,pt.smaller⟩,
   pt.left.here.1,pt.right.here.1,pt.suffixPath,pt.low,pt.high,pt.change⟩

theorem ThinTrack.deep (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (f : StableFrame M x b a r u m) (pt : ThinTrack M rk x b i a u m l)
    (br : ThinBridge M x b a (x+l) (a+l))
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
  have eq := plain H.std hv f.gap.size.le (by omega : a+l < a+u) pt.right.here.1
    (pt.right.no_jump H.std (by omega))
  have st := Sibling.take (i:=a+u) H.std
  have hl : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have em : CL (M.take (a+u)) (a+l) = [] := children_nil_next (fun ha => right (anc0_of_take ha))
  rw [(output h hh (by omega) (pt.smaller.trans hr)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.gap.size).1.1 hl,eq,em,children_nil_next right] at gain
  exact (lt_irrefl _ gain).elim


#print axioms ExitPoint.upper
#print axioms ThinTrack.level
#print axioms ThinTrack.deep
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

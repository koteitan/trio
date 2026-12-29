import Inverse.VaultReturnPastForward

/-! # At a direct gap a final changing index is below the shifted levels -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem StableFrame.end_low (hs : standard M) (f : StableFrame M x b a r (l+1) m)
    (fit : Fit M x a r (l+1)) (zero : entry M 2 a = 0) (left : x+l+1 ∈ children M x)
    (jump : upg M (a+l) = some j) : entry M 1 (x+l) ≤ entry M 1 x := by
  have := f.len
  have := f.size
  have := f.gap.size
  have := f.inside
  have := (mem_children f.left).1
  have old : l < l+1 := by omega
  have path : Anc0 M a (a+l) := by simpa [← Nat.add_assoc] using f.target.path
  obtain ⟨i,hp,hq,col',cases⟩ := upg_spec jump
  have pa : Anc0 M i a := by
    rcases anc0_total (anc0_of_par _ _ _ _ hp) path with h|h
    · exact h
    by_cases eq : i = a
    · subst i; exact .refl _
    have := anc0_e0_lt h (Ne.symm eq)
    have := e0_of_col col'
    have := fit.depth
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have drop := f.gap.drop
    rw [entry_col M (a+(l+1))] at drop
    simp only [heartCol,TRIO.collt,← Nat.add_assoc] at drop
    rcases cases with rfl|⟨_,lt⟩
    · omega
    have := upg_climb_e0 jump (by omega)
    omega
  have lt : i < a := pa.le.lt_of_ne (by
    rintro rfl
    rw [end_plain_at hs fit f.gap left zero hp] at jump
    contradiction)
  have lower (k) (ak : Anc0 M a k) (ha : Anc0 M k (a+l)) :
      entry M 1 (a+l) ≤ entry M 1 k := by
    by_cases e : k = a+l
    · rw [e]
    exact (par1_facts hp).2.2.2 _ (pa.trans ak) ha (by have := ak.le;omega) e
  have ng := unguarded (by omega : a < a+l) (lower a (.refl _) path) (.refl _)
  have eq := f.gap.same.low_middle old (by omega) (by omega) ng
  have sub := (f.gap.same.ancestor old.le (Nat.zero_le l) (f.gap.same.depth old)).mpr path
  change Anc0 M x (x+l) at sub
  by_contra! high
  apply ng
  apply (f.gap.same.guarded old (by omega) (by omega)).mp
  apply (le1_window (by omega) sub).mpr
  intro k hk h ne
  have := hk.le
  have := h.le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  by_contra! low
  have e := f.gap.same.low_middle (by omega : q < l+1) (by omega) (by omega)
    (mt (f.gap.same.guarded (by omega) (by omega) (by omega)).mpr
      (unguarded (by omega : x < x+q) low (.refl _)))
  have ha := (f.gap.same.ancestor old.le (by omega : q ≤ l) (f.gap.same.depth old)).mp h
  have := lower _ (anc_between path _ (by omega) ha.le) ha
  omega



theorem PastNode.last_low (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (bot : entry M 2 (x+l) = 0)
    (fit : Fit M x a r u) (zero : entry M 2 a = 0)
    (sm : rk true (a+l) < rk true a) (hr : rk true a < rk true n)
    (off : ¬ Anc0 M (x+m) (x+u)) (end' : u = l+1) :
    LowSpan M rk x b a u l := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  subst u
  have al := f.gap.size
  have child := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega))
    (by omega) off
  have right : entry M 2 (a+l) = 0 := (e2_of_col (f.gap.same _ pt.old)).trans bot
  have gain : (valuation (M.take (a+(l+1)))).v (a+l) < (valuation M).v (a+l) := growth.gain
  have le : (valuation (M.take b)).v (x+l) ≤ (valuation M).v (a+l) := growth.le
  have low : entry M 1 (x+l) ≤ entry M 1 x := by
    cases e : upg M (a+l) with
    | none => exact (gain.ne (plain H.std hv al.le (by omega) right e).symm).elim
    | some j => exact f.end_low H.std fit zero child e
  refine ⟨by omega,pt.old,by rw [← Nat.add_assoc,Nat.add_sub_cancel];exact .refl _,low,right,sm,.inr ?_,?_⟩
  · rw [o_cl_eq (consistent (Sibling.take H.std).1 (Sibling.take H.std).2)
        (hv _ al).1.1 (by rw [List.length_take];omega),
      (output h hh (by omega) (sm.trans hr)).1]
    exact psi_lt_psi_z_iff.mpr (.inl gain)
  rw [o_cl_eq (consistent (Sibling.take H.std).1 (Sibling.take H.std).2)
        (hv _ f.size).1.1 (by rw [List.length_take];omega),
      (output h hh (by omega) (sm.trans hr)).1]
  rcases le.lt_or_eq with lt|eq
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  have nil (i) : CL (M.take (i+(l+1))) (i+l) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children he)
    rw [List.length_take] at le;omega
  rw [eq,(pt.rows H.std hv f).1,(pt.rows H.std hv f).2,nil,nil]
  exact le_rfl

#print axioms PastNode.last_low
#print axioms StableFrame.end_low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnSpanInternal

/-! # An external upgrade candidate is already an ancestor before every return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L : List T}

theorem Chase.road (ch : Chase M rk y B a L) :
    Anc0 M y a ∧ ∀ k, Anc0 M y k → Anc0 M k a → entry M 1 y ≤ entry M 1 k := by
  induction ch with
  | start =>
    refine ⟨.refl _,?_⟩
    intro k l r
    rw [l.le.antisymm r.le]
  | @move i k a q D P w path step ih =>
    have bound := ih.2 i ih.1 (.refl i)
    rcases step.next with ⟨_,f,_⟩|⟨_,f⟩
    · refine ⟨ih.1.trans f.path,?_⟩
      intro j left right
      by_cases e : j = a
      · subst j;exact bound.trans_eq f.mid
      exact ih.2 _ left (anc0_par right e (mem_children_iff.mp f.child).2)
    refine ⟨ih.1.trans f.path,?_⟩
    intro j left right
    rcases anc0_total right f.path with h|h
    · exact ih.2 _ left h
    by_cases e : j = i
    · subst j;exact bound
    exact bound.trans ((le1_window step.size f.path).mp f.guard _ h right e).le

set_option maxHeartbeats 900000 in
theorem Chase.external_candidate (hs : standard M)
    (ch : Chase M rk y B a L) (base : HeartMatch M x y 0 u)
    (f : HeartMatch M x a r u) (before : x < y) (size : a+u < M.length)
    (hj : j+1 = u) (path : Anc0 M x (x+j)) (bot : entry M 2 y = 0)
    (low : ¬ TRIO.le1 M a (a+j)) (ba : b < a)
    (cand : Candidate M (a+j) b (entry M 0 (x+u) + (entry M 0 a - entry M 0 x))) :
    b < y ∧ Candidate M (y+j) b (entry M 0 y + 1) := by
  obtain ⟨mid,zero,⟨c,hp,hq,col'⟩,ha,hb,hd⟩ := cand
  obtain ⟨road,above⟩ := ch.road
  have := road.le
  have lt : j < u := by omega
  have root := base.base (by omega) (by omega)
  rw [Nat.add_zero] at root
  have pa : Anc0 M a (a+j) := (f.ancestor lt.le (Nat.zero_le _) (f.depth lt)).mp path
  have py : Anc0 M y (y+j) := (base.ancestor lt.le (Nat.zero_le _) (base.depth lt)).mp path
  have ab := earlier_path pa ha ba.le
  have ca := (anc0_of_par M 1 _ _ hq).trans ab
  have cb := par_lt _ _ _ _ hq
  have gp := le1_par1_up (le1_self (by omega)) hp (by omega)
  have hw := (le1_window gp.2.1 (row_one gp)).mp gp
  have mm := (f.low_middle lt (by omega) size.le low).trans (by
    rw [base.middle lt,ite_self,Nat.add_zero] : entry M 1 (x+j) = entry M 1 (y+j))
  have zm : entry M 2 (y+j) = entry M 2 (a+j) :=
    (e2_of_col (base j lt)).trans (e2_of_col (f j lt)).symm
  have bound : entry M 1 c < entry M 1 x := by
    by_contra! h
    have gx : TRIO.le1 M x (x+j) := by
      apply (le1_window (by omega) path).mpr
      intro e he he' ne'
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le he.le
      have := he'.le
      by_contra! none
      have old := f.middle (by omega : w < u)
      rw [if_neg (fun g => none.not_gt ((le1_window g.2.1 (row_one g)).mp g _ (row_one g)
        (.refl _) ne'))] at old
      have ha' := (f.ancestor lt.le (by omega : w ≤ j) (f.depth lt)).mp he'
      have := hw _ (ca.trans (anc_between pa _ (by omega) ha'.le)) ha' (by omega)
      omega
    exact low ((f.guarded lt (by omega) (by omega)).mp gx)
  have cy : c < y := by
    by_contra! h
    have := above c (earlier_path ca road h) ca
    omega
  have by' : b < y := by
    by_contra! h
    have ne : y ≠ b := by intro e;subst b;have := e2_of_col col';omega
    exact cy.not_ge (anc0_par (earlier_path ab road h) ne (par0_of_upgshape hq (e0_of_col col'))).le
  have bypath := earlier_path road ab by'.le
  have cypath := earlier_path road ca cy.le
  have sub := cypath.trans py
  have gy : TRIO.le1 M c (y+j) := by
    apply (le1_window (by omega) sub).mpr
    intro k hk h' ne
    rcases anc0_total h' py with old|later
    · exact hw k hk ((old.trans road).trans pa) ne
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le later.le
    have := h'.le
    have ax := (base.ancestor lt.le (by omega : v ≤ j) (base.depth lt)).mpr h'
    have ar := (f.ancestor lt.le (by omega : v ≤ j) (f.depth lt)).mp ax
    have := hw _ (ca.trans (anc_between pa _ (by omega) ar.le)) ar (by omega)
    have e := base.middle (by omega : v < u)
    have he := f.middle (by omega : v < u)
    rw [ite_self,Nat.add_zero] at e
    split at he
    · rename_i g
      by_cases eq : x+v = x
      · rw [eq] at e;omega
      have := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) eq
      omega
    omega
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
  exact ⟨by',by omega,by omega,⟨c,par_of_window hs (by omega) gy (by omega),hq,by rwa [← mm]⟩,
    bypath.trans py,by omega,(anc0_e0_lt bypath by'.ne).trans (Nat.lt_succ_self _)⟩


#print axioms Chase.road
#print axioms Chase.external_candidate
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

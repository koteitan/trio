import Inverse.VaultReturnStableClosed

/-! # Low segments of a single rise, including a copy which agrees beyond the cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T} {l : Nat}
structure LowCopy (M : Mat) (x a u l : Nat) : Prop where
  late : 0 < l
  old : l < u
  path : Anc0 M (a+l) (a+u-1)
  low : entry M 1 (x+l) ≤ entry M 1 x
  zero : entry M 2 (a+l) = 0

namespace LowCopy
variable (f : LowCopy M x a u l)
include f

theorem paths (gap : HeartMatch M x a r u) (hl : l ≤ j) (le : j < u) :
    Anc0 M (x+l) (x+j) ∧ Anc0 M (a+l) (a+j) := by
  have path := anc_between f.path (a+j) (by omega) (by omega)
  exact ⟨(gap.ancestor le.le hl (gap.depth le)).mpr path,path⟩

theorem aligned (gap : HeartMatch M x a r u) :
    Aligned M (x+l) (a+l) (u-l) := by
  have := gap.depth f.old
  have := f.late
  intro q hq
  have lt : l+q < u := by omega
  have ng := unguarded (by omega : x < x+l) f.low (f.paths gap (by omega) lt).1
  have mid := gap.middle lt
  rw [if_neg ng] at mid
  have zero : entry M 2 (a+(l+q)) = entry M 2 (x+(l+q)) := e2_of_col (gap _ lt)
  rw [Nat.add_assoc,Nat.add_assoc]
  have := gap.depth lt
  exact ⟨by omega,by omega,zero.symm⟩


theorem synced {V U : T} (gap : HeartMatch M x a r u) (xl : x+u < M.length)
    (maps : ∀ t, 1 < t → t ≤ u → BranchStep M x a t V U) :
    Synced M (x+l) (a+l) (u-l) := by
  intro t ht j hj
  have := f.old
  have := f.late
  obtain ⟨_,q,eq,map⟩ := maps (l+t) (by omega) (by omega)
  have sub := (f.paths gap (by omega : l ≤ l+j) (by omega)).1
  have low : entry (M.take (x+(l+t))) 1 (x+l) ≤ entry (M.take (x+(l+t))) 1 x := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact f.low
  have ng := unguarded (by omega : x < x+l) low (anc0_to_take sub (by omega : x+(l+j) < x+(l+t)))
  have e := map.low _ (by omega) (by rw [List.length_take];omega) ng
  rw [show x+(l+j)+q = a+(l+j) by omega] at e
  simp only [Nat.add_assoc]
  exact ⟨e.1.symm,e.2.symm⟩


end LowCopy

set_option maxHeartbeats 700000 in
theorem LowCopy.transfer (hs : standard M) (hv : Prior M) (f : LowCopy M x a u l)
    (gap : HeartMatch M x a r u) (before : x < a) (br : Anc0 M x (x+u))
    (size : a+u < M.length) (guard : GuardTransfer M x a)
    (map : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U) :
    StrictTransfer M (x+l) (a+l) (u-l) := by
  intro s i hl gd lt
  rw [Nat.add_assoc] at gd lt ⊢
  have := f.old
  have := f.late
  have sub : l+s < u := by omega
  have low := unguarded (by omega : x < x+l) f.low (f.paths gap (by omega) sub).1
  have hx := anc_between br (x+(l+s)) (by omega) (by omega)
  have ha : Anc0 M a (a+(l+s)) := (gap.ancestor sub.le (Nat.zero_le _) (gap.depth sub)).mp hx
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
    have p := (gap.ancestor sub.le (by omega : q ≤ l+s) (gap.depth sub)).mpr h'
    have := win _ (prev.trans (anc_between hx _ (by omega) p.le)) p (by omega)
    have := gap.middle (by omega : q < u)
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
  have mid := gap.middle (by omega : q < u)
  rw [if_neg ng,Nat.add_zero] at mid
  have pa := (gap.ancestor sub.le ql.le (gap.depth sub)).mp path
  have gr : TRIO.le1 M (a+q) (a+(l+s)) := by
    apply (le1_window (by omega) pa).mpr
    intro j hj h' ne
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by have := hj.le;omega : a ≤ j)
    have := hj.le
    have := h'.le
    have p := (gap.ancestor sub.le (by omega : z ≤ l+s) (gap.depth sub)).mpr h'
    have := win _ (anc_between path _ (by omega) p.le) p (by omega)
    have := gap.middle (by omega : z < u)
    omega
  refine ⟨_,gr,mid,?_⟩
  have tok := (map.low (x+q) (by omega) (by rw [List.length_take];omega)
    (by rw [take_guard (by omega) (by omega)];exact ng)).2
  rw [show x+q+(a-x) = a+q by omega,
    guard_read hs hv gr (by omega) (by omega) size.le,
    guard_read hs hv gd lt (by omega) (by omega)] at tok
  exact tok




set_option maxHeartbeats 900000 in
theorem Chase.root_candidate (hs : standard M)
    (ch : Chase M rk y B a L) (base : HeartMatch M x y 0 u)
    (f : HeartMatch M x a r u) (before : x ≤ y) (size : a+u < M.length)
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





#print axioms LowCopy.transfer
#print axioms LowCopy.synced
#print axioms Chase.root_candidate
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnThinPrefix

/-! # A thin branch stays thin through drops to any intermediate middle level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem guard_below (ch : k ∈ children M i) (gd : TRIO.le1 M x k) (ne : x ≠ k) :
    TRIO.le1 M x i := by
  have a := row_one gd
  have b := anc0_par a ne (mem_children_iff.mp ch).2
  exact (le1_window ((mem_children ch).1.trans (mem_children ch).2) b).mpr fun j h h' n =>
    (le1_window gd.2.1 a).mp gd _ h (h'.trans (anc0_of_child ch)) n

theorem guard_child (ch : k ∈ children M i) (gd : TRIO.le1 M x i)
    (up : entry M 1 x < entry M 1 k) : TRIO.le1 M x k := by
  have a := row_one gd
  apply (le1_window (mem_children ch).2 (a.trans (anc0_of_child ch))).mpr
  intro j h h' n
  rcases eq_or_ne j k with rfl|e
  · exact up
  exact (le1_window gd.2.1 a).mp gd _ h (anc0_par h' e (mem_children_iff.mp ch).2) n

theorem guard_level (hs : standard M) (hl : i < M.length) (le : m ≤ entry M 1 i) :
    ∃ j, TRIO.le1 M j i ∧ entry M 1 j = m := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases le.eq_or_lt with eq|lt
    · exact ⟨i,le1_self hl,eq.symm⟩
    have X := (sInvXJ_std hs.1 hs.2).1
    obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 i)
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have qi := par_lt _ _ _ _ hp
    obtain ⟨j,g,e⟩ := ih q qi (by omega) (by omega)
    exact ⟨j,le1_par1_up g hp hl,e⟩

theorem Thin.return_to (hs : standard M) (thin : Thin M i)
    (gd : TRIO.le1 M i q) (ch : k ∈ children M q)
    (mid : entry M 1 i = entry M 1 k) (bot : entry M 2 k = 0) : Thin M k := by
  rcases eq_or_ne q i with rfl|ne
  · exact thin.descend hs ch mid.le
  have f := first_of_guard (row_one gd) gd ne ch mid.ge
  have X := (sInvXJ_std hs.1 hs.2).1
  have := (row_one gd).le
  have := (mem_children ch).1
  obtain ⟨d,hd,_⟩ := child_toward f.path (by omega) (mem_children ch).2
  have h₂ := first_child hd
  refine ⟨bot,?_⟩
  intro j hj
  have h₁ := first_child hj
  have hk := (mem_children h₁).2
  have := X.r0p _ _ (mem_children_iff.mp h₁).2
  have := X.r0p _ _ (mem_children_iff.mp h₂).2
  have := X.r1s _ _ (mem_children_iff.mp h₂).2
  have := thin.2 _ h₂
  have := anc0_e0_lt f.path (by omega)
  have h := core_prefix hs f (by omega) hk mid (thin.1.trans bot.symm) (by
    intro z _ _;obtain rfl : z = k+1 := by omega
    omega)
  rw [List.drop_eq_getElem_cons hk,← col_getElem' hk,List.take_succ_cons,List.take_zero] at h
  have hl := sle_at (t:=0) h (by simp) (by
    simp only [TRIO.shiftr01,List.length_map,List.length_take,List.length_drop];omega)
    (fun _ h => by omega)
  have e : col (TRIO.shiftr01 (entry M 0 k-entry M 0 i) 0 ((M.drop (i+1)).take (k+1-i))) 0 =
      (entry M 0 (i+1)+(entry M 0 k-entry M 0 i),entry M 1 (i+1)+0,entry M 2 (i+1)) := by
    rw [col_getElem' (by simp only [TRIO.shiftr01,List.length_map,List.length_take,List.length_drop];omega)]
    simp only [TRIO.shiftr01,List.getElem_map,List.getElem_take,List.getElem_drop,Nat.add_zero,
      ← col_getElem' (by omega : i+1 < M.length)]
    rfl
  rw [e,show col [col M (k+1)] 0 = col M (k+1) by rfl,entry_col M (k+1)] at hl
  simp only [TRIO.collt,Prod.mk.injEq] at hl
  by_cases lo : entry M 1 (k+1) ≤ entry M 1 k
  · have lev : Level M k := ⟨bot,fun _ child => (child_mid hs h₁ child (mem_children child).1).trans lo⟩
    exact lev.child_zero hs hj
  exact (thin_of_first hs bot (by omega)).2 j hj

structure ThinAbove (M : Mat) (x i : Nat) : Prop where
  guard : TRIO.le1 M x i
  high : entry M 1 x < entry M 1 i
  all : ∀ j, TRIO.le1 M j i → entry M 1 x < entry M 1 j → Thin M j

theorem ThinAbove.here (f : ThinAbove M x i) : Thin M i := f.all i (le1_self f.guard.2.1) f.high

theorem ThinAbove.down (hs : standard M) (f : ThinAbove M x i)
    (ch : k ∈ children M i) (up : entry M 1 x < entry M 1 k) : ThinAbove M x k := by
  refine ⟨guard_child ch f.guard up,up,?_⟩
  intro j gd gt
  rcases eq_or_ne j k with rfl|ne
  · rcases le_total (entry M 1 i) (entry M 1 j) with le|le
    · exact f.here.descend hs ch le
    obtain ⟨q,hq,eq⟩ := guard_level hs f.guard.2.1 le
    exact (f.all q hq (by omega)).return_to hs hq ch eq (f.here.2 _ ch)
  exact f.all j (guard_below ch gd ne) gt


#print axioms Thin.return_to
#print axioms ThinAbove.down
#print axioms guard_level
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

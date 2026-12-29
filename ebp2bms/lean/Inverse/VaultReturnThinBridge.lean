import Inverse.VaultReturnThinGuards

/-! # Transfer equal subscripts above a shifted middle ancestor -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem guard_mid_le (g : TRIO.le1 M j i) : entry M 1 j ≤ entry M 1 i := by
  rcases eq_or_ne i j with e|ne
  · rw [e]
  exact ((le1_window g.2.1 (row_one g)).mp g i (row_one g) (.refl _) ne).le

theorem guard_above (hs : standard M) (hp : par M 1 i = some x)
    (gd : TRIO.le1 M j i) (gt : entry M 1 x < entry M 1 j) : j = i := by
  by_contra ne
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
  have := (le1_window gd.2.1 (row_one gd)).mp gd i (row_one gd) (.refl _) (Ne.symm ne)
  omega

theorem ThinAbove.start (hs : standard M) (hp : par M 1 i = some x)
    (hl : i < M.length) (th : Thin M i) : ThinAbove M x i := by
  refine ⟨le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hl)) hp hl,par1_entry_lt hp,?_⟩
  intro j gd gt
  rw [guard_above hs hp gd gt];exact th

theorem ThinAbove.no_jump (hs : standard M) (f : ThinAbove M x i)
    (up : entry M 1 x+1 < entry M 1 i) : upg M i = none := by
  cases hu : upg M i with
  | none => rfl
  | some j =>
    obtain ⟨k,hp,hq,eq,_⟩ := upg_spec hu
    have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
    have il := f.guard.2.1
    have gd := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans il)) hp il
    have child : j ∈ children M k := mem_children_iff.mpr
      ⟨upg_lt il hu,par0_of_upgshape hq (e0_of_col eq)⟩
    have zero := (f.all k gd (by omega)).2 _ child
    have := e2_of_col eq
    omega

structure ThinBridge (M : Mat) (x b a i j : Nat) : Prop where
  left : ThinAbove M x i
  right : ThinAbove M a j
  offset : entry M 1 i + entry M 1 a = entry M 1 j + entry M 1 x
  copy : ∀ d, TRIO.le1 M d i → entry M 1 x < entry M 1 d →
    ∃ k, TRIO.le1 M k j ∧ entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x ∧
      (valuation (M.take b)).v d = (valuation M).v k

theorem ThinBridge.start (hs : standard M)
    (hp : par M 1 i = some x) (hq : par M 1 j = some a)
    (il : i < M.length) (jl : j < M.length)
    (left : Thin M i) (right : Thin M j)
    (eq : (valuation (M.take b)).v i = (valuation M).v j) : ThinBridge M x b a i j := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have := T0H10Core.par1_row_eq_succ X.r1s hq
  refine ⟨ThinAbove.start hs hp il left,ThinAbove.start hs hq jl right,by omega,?_⟩
  intro d gd gt
  rw [guard_above hs hp gd gt]
  exact ⟨j,le1_self jl,by omega,eq⟩

theorem ThinBridge.same (w : ThinBridge M x b a i j) :
    (valuation (M.take b)).v i = (valuation M).v j := by
  obtain ⟨k,gd,mid,eq⟩ := w.copy i (le1_self w.left.guard.2.1) w.left.high
  have := w.offset
  obtain rfl : k = j := by
    by_contra ne
    have := (le1_window gd.2.1 (row_one gd)).mp gd j (row_one gd) (.refl _) (Ne.symm ne)
    omega
  exact eq

theorem ThinBridge.down (hs : standard M)
    (w : ThinBridge M x b a i j) (ch : d ∈ children M i) (peer : k ∈ children M j)
    (up : entry M 1 x+1 < entry M 1 d)
    (mid : entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x)
    (db : d < b) (bl : b < M.length) : ThinBridge M x b a d k := by
  have left := w.left.down hs ch (by omega)
  have right := w.right.down hs peer (by omega)
  have dl := (mem_children ch).2
  have kl := (mem_children peer).2
  refine ⟨left,right,mid,?_⟩
  intro q gd gt
  rcases eq_or_ne q d with e|ne
  case inr =>
    obtain ⟨m,g,eq,same⟩ := w.copy q (guard_below ch gd ne) gt
    have := (le1_window dl (row_one gd)).mp gd d (row_one gd) (.refl _) (Ne.symm ne)
    exact ⟨m,guard_child peer g (by omega),eq,same⟩
  subst q
  refine ⟨k,le1_self kl,mid,?_⟩
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 d)
  have ml := par_lt _ _ _ _ hp
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have gm := le1_par1_up (le1_self (ml.trans dl)) hp dl
  obtain ⟨t,g,eq,same⟩ := w.copy _ (guard_below ch gm ml.ne) (by omega)
  have hq := par_of_window hs kl (guard_child peer g (by omega : entry M 1 t < entry M 1 k)) (by omega)
  have st := Sibling.take (i:=b) hs
  have no : upg (M.take b) d = none := by
    cases h' : upg (M.take b) d with
    | none => rfl
    | some z =>
      have := (upg_of_take h').2
      rw [left.no_jump hs up] at this;contradiction
  rw [((consistent st.1 st.2) _ (by rw [List.length_take];omega : d < (M.take b).length)).2,
    ((consistent hs.1 hs.2) _ kl).2,vRhs,vRhs,entry_take M 1 db,entry_take M 2 db,
    if_neg (by omega : entry M 1 d ≠ 0),if_neg (by omega : entry M 1 k ≠ 0),
    if_pos left.here.1,if_pos right.here.1,par_take M 1 _ db,hp,hq,no,right.no_jump hs (by omega)]
  change sf (add ((valuation (M.take b)).v m) one) = sf (add ((valuation M).v t) one)
  rw [same]


#print axioms ThinBridge.down
#print axioms ThinBridge.start
#print axioms ThinAbove.no_jump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnZeroTail

/-! # Equal indices along paths of bottom-zero children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure ZeroAbove (M : Mat) (x i : Nat) : Prop where
  guard : TRIO.le1 M x i
  high : entry M 1 x < entry M 1 i
  all : ∀ j, TRIO.le1 M j i → entry M 1 x < entry M 1 j →
    entry M 2 j = 0 ∧ ∀ k ∈ children M j, Anc0 M k i → entry M 2 k = 0

theorem ZeroAbove.here (f : ZeroAbove M x i) : entry M 2 i = 0 :=
  (f.all i (le1_self f.guard.2.1) f.high).1

theorem ZeroAbove.start (hs : standard M) (hp : par M 1 i = some x)
    (hl : i < M.length) (bot : entry M 2 i = 0) : ZeroAbove M x i := by
  refine ⟨le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hl)) hp hl,par1_entry_lt hp,?_⟩
  intro j gd gt
  rw [guard_above hs hp gd gt]
  exact ⟨bot,fun k hc ha => ((mem_children hc).1.not_ge ha.le).elim⟩

theorem ZeroAbove.down (f : ZeroAbove M x i)
    (ch : k ∈ children M i) (bot : entry M 2 k = 0) (up : entry M 1 x < entry M 1 k) :
    ZeroAbove M x k := by
  refine ⟨guard_child ch f.guard up,up,?_⟩
  intro j gd gt
  rcases eq_or_ne j k with rfl|ne
  · exact ⟨bot,fun m hc ha => ((mem_children hc).1.not_ge ha.le).elim⟩
  obtain ⟨hb,rest⟩ := f.all j (guard_below ch gd ne) gt
  refine ⟨hb,?_⟩
  intro m hc ha
  rcases eq_or_ne m k with rfl|off
  · exact bot
  exact rest m hc (anc0_par ha off (mem_children_iff.mp ch).2)

theorem ZeroAbove.no_jump (hs : standard M) (f : ZeroAbove M x i)
    (up : entry M 1 x+1 < entry M 1 i) : upg M i = none := by
  cases hu : upg M i with
  | none => rfl
  | some j =>
    obtain ⟨k,hp,hq,eq,where'⟩ := upg_spec hu
    have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s hp
    have il := f.guard.2.1
    have ki := par_lt _ _ _ _ hp
    have gd := le1_par1_up (le1_self (ki.trans il)) hp il
    have child : j ∈ children M k := mem_children_iff.mpr
      ⟨upg_lt il hu,par0_of_upgshape hq (e0_of_col eq)⟩
    obtain ⟨zero,below⟩ := f.all k gd (by omega)
    have := e2_of_col eq
    rcases where' with rfl|⟨path,_⟩
    · obtain ⟨d,ch,on⟩ := child_toward (row_one gd) ki.ne il
      have lo : ZeroChild M k d := ⟨ch,zero,below _ ch on⟩
      have := lo.zero hs child (by have := on.le;omega)
      omega
    have := below _ child path
    omega

structure ZeroBridge (M : Mat) (x b a i j : Nat) : Prop where
  left : ZeroAbove M x i
  right : ZeroAbove M a j
  offset : entry M 1 i + entry M 1 a = entry M 1 j + entry M 1 x
  copy : ∀ d, TRIO.le1 M d i → entry M 1 x < entry M 1 d →
    ∃ k, TRIO.le1 M k j ∧ entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x ∧
      (valuation (M.take b)).v d = (valuation M).v k

theorem ZeroBridge.start (hs : standard M)
    (hp : par M 1 i = some x) (hq : par M 1 j = some a)
    (il : i < M.length) (jl : j < M.length)
    (left : entry M 2 i = 0) (right : entry M 2 j = 0)
    (eq : (valuation (M.take b)).v i = (valuation M).v j) : ZeroBridge M x b a i j := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have := T0H10Core.par1_row_eq_succ X.r1s hq
  refine ⟨ZeroAbove.start hs hp il left,ZeroAbove.start hs hq jl right,by omega,?_⟩
  intro d gd gt
  rw [guard_above hs hp gd gt]
  exact ⟨j,le1_self jl,by omega,eq⟩

theorem ZeroBridge.same (w : ZeroBridge M x b a i j) :
    (valuation (M.take b)).v i = (valuation M).v j := by
  obtain ⟨k,gd,mid,eq⟩ := w.copy i (le1_self w.left.guard.2.1) w.left.high
  have := w.offset
  obtain rfl : k = j := by
    by_contra ne
    have := (le1_window gd.2.1 (row_one gd)).mp gd j (row_one gd) (.refl _) (Ne.symm ne)
    omega
  exact eq

theorem ZeroBridge.down (hs : standard M)
    (w : ZeroBridge M x b a i j) (ch : d ∈ children M i) (peer : k ∈ children M j)
    (bz : entry M 2 d = 0) (bk : entry M 2 k = 0)
    (up : entry M 1 x+1 < entry M 1 d)
    (mid : entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x)
    (db : d < b) (bl : b < M.length) : ZeroBridge M x b a d k := by
  have left := w.left.down ch bz (by omega)
  have right := w.right.down peer bk (by omega)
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
    if_pos left.here,if_pos right.here,par_take M 1 _ db,hp,hq,no,right.no_jump hs (by omega)]
  change sf (add ((valuation (M.take b)).v m) one) = sf (add ((valuation M).v t) one)
  rw [same]




#print axioms ZeroAbove.no_jump
#print axioms ZeroBridge.down
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

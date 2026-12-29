import Inverse.VaultReturnBumpChoice

/-! # Pass a chain of higher middle entries on the way to a lower child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure LowerLink (M : Mat) (i k : Nat) : Prop where
  path : Anc0 M i k
  size : k < M.length
  low : entry M 1 k ≤ entry M 1 i
  up : ∀ {q}, TRIO.le1 M q i → entry M 1 q < entry M 1 k → TRIO.le1 M q k
  down : ∀ {q}, TRIO.le1 M q k → q ≠ k → TRIO.le1 M q i

theorem LowerLink.single (ch : k ∈ children M i) (lo : entry M 1 k ≤ entry M 1 i) :
    LowerLink M i k :=
  ⟨anc0_of_child ch,(mem_children ch).2,lo,guard_child ch,guard_below ch⟩

theorem LowerLink.previous (ch : j ∈ children M i) (next : LowerLink M j k)
    (lo : entry M 1 k ≤ entry M 1 i) : LowerLink M i k := by
  refine ⟨(anc0_of_child ch).trans next.path,next.size,lo,
    fun g lt => next.up (guard_child ch g (lt.trans_le next.low)) lt,?_⟩
  intro q g ne
  have lt := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) (Ne.symm ne)
  exact guard_below ch (next.down g ne) (by have := next.low;rintro rfl;omega)

theorem LowerLink.zero (path : LowerLink M i k) (f : ZeroAbove M x i)
    (bot : entry M 2 k = 0) (up : entry M 1 x < entry M 1 k) : ZeroAbove M x k := by
  refine ⟨path.up f.guard up,up,?_⟩
  intro j gd gt
  rcases eq_or_ne j k with rfl|ne
  · exact ⟨bot,fun m hc ha => ((mem_children hc).1.not_ge ha.le).elim⟩
  have g := path.down gd ne
  obtain ⟨hb,rest⟩ := f.all j g gt
  refine ⟨hb,?_⟩
  intro m hc ha
  apply rest _ hc
  rcases anc0_total ha path.path with h|rev
  · exact h
  have lt := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (Ne.symm ne)
  by_cases he : i = m
  · subst m;exact .refl _
  have eq := anc0_par rev he (mem_children_iff.mp hc).2
  have := eq.le
  have := (row_one g).le
  have : i = j := by omega
  subst i
  exact ((lt.trans_le path.low).false).elim

theorem ZeroBridge.lower (hs : standard M)
    (w : ZeroBridge M x b a i j) (ch : LowerLink M i d) (peer : LowerLink M j k)
    (bz : entry M 2 d = 0) (bk : entry M 2 k = 0)
    (up : entry M 1 x+1 < entry M 1 d)
    (mid : entry M 1 d + entry M 1 a = entry M 1 k + entry M 1 x)
    (db : d < b) (bl : b < M.length) : ZeroBridge M x b a d k := by
  have left := ch.zero w.left bz (by omega)
  have right := peer.zero w.right bk (by omega)
  have dl := ch.size
  have kl := peer.size
  refine ⟨left,right,mid,?_⟩
  intro q gd gt
  rcases eq_or_ne q d with e|ne
  case inr =>
    obtain ⟨m,g,eq,same⟩ := w.copy q (ch.down gd ne) gt
    have := (le1_window dl (row_one gd)).mp gd d (row_one gd) (.refl _) (Ne.symm ne)
    exact ⟨m,peer.up g (by omega),eq,same⟩
  subst q
  refine ⟨k,le1_self kl,mid,?_⟩
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 d)
  have ml := par_lt _ _ _ _ hp
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have gm := le1_par1_up (le1_self (ml.trans dl)) hp dl
  obtain ⟨t,g,eq,same⟩ := w.copy _ (ch.down gm ml.ne) (by omega)
  have hq := par_of_window hs kl (peer.up g (by omega : entry M 1 t < entry M 1 k)) (by omega)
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







#print axioms LowerLink.zero
#print axioms ZeroBridge.lower
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

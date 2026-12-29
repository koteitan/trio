import Inverse.VaultReturnIndexSlot

/-! # Remove one common triple from an index comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem IndexSlot.advance (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (len : x+u < b) (bl : b < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m)
    (tr : Triple M (a+m)) (l : m+2 < u) :
    IndexSlot M rk x b a u (m+3) := by
  have al := gap.size
  have cl := f.left
  have ch := f.right
  obtain ⟨hi,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have more := tr.further hs hv h hh hr f.small fit gap br zero len bl l cl ch
    (by omega) top bot f.inc.ne
  have other := gap.same.triple hs (by omega) l ch (by omega) tr
  obtain ⟨next,jump⟩ := other.guide hs cl br zero (by omega) (by omega)
  obtain ⟨next',jump'⟩ := tr.guide hs ch target bot (by omega) (by omega)
  have st := Sibling.take (i:=a+u) hs
  have old := tr.take (by omega : a+m+2 < a+u)
  have root := read_prefix hs hv (by omega : a+m < a+u) (mem_children ch).1 al.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  obtain ⟨high,repr⟩ := old.value st (hv _ al).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      a+m ∈ children _ a)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  rw [root] at high repr
  have left := other.take (by omega : x+m+2 < b)
  obtain ⟨pos,eq⟩ := left.value (Sibling.take hs) (hv _ bl).1.1
    (by rw [children_take,List.mem_filter];exact ⟨cl,decide_eq_true (by omega)⟩ :
      x+m ∈ children _ x)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),lz])
  obtain ⟨rd,_,full⟩ := tr.ranked hs h hh ch (by omega) top hr f.small
  have cmp := strip_change ((hv _ bl).1.1.ot_v _ left.size) pos ab high
    (f.above.trans_eq eq) (repr.symm.trans_le (f.lower.trans_eq eq))
    (eq.symm.trans_le (f.upper.trans_eq full)) (repr.symm.trans_lt (f.inc.trans_eq full))
  have mid : entry M 1 (a+m+2) ≠ 0 := by rw [tr.mid];omega
  have z' := (tr.leaf hs).1
  have sm := (((h.rank _ tr.size).2.2 mid).2.1 z' _ jump').trans rd
  rw [left_jump hs hv bl (by omega : x+m+2+1 < b) jump,
    left_jump hs hv al (by omega : a+m+2+1 < a+u) jump',
    upgraded h tr.size (rd.trans hr) mid z' jump'] at cmp
  exact ⟨next,next',more,sm,cmp.1,cmp.2.1,cmp.2.2.1,cmp.2.2.2⟩


#print axioms IndexSlot.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

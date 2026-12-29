import Inverse.VaultReturnSourceIndex

/-! # Pull equality and a lower bound back through each three-column branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Triple.read_next (hs : standard M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (br : HighBranch M i (i+u-1)) (ch : i+m ∈ children M i)
    (zero : entry M 2 i = 0) (size : i+u < M.length)
    (hr : rk true i < rk true n) (sm : rk false (i+m) < rk true i)
    (tr : Triple M (i+m)) (len : m+3 < u) :
    i+(m+3) ∈ children M i ∧ rk false (i+(m+3)) < rk true i ∧
      (valuation M).v (i+m) = add ((valuation M).v i) (Om ((valuation M).v (i+(m+3)))) := by
  obtain ⟨hi,top⟩ := br.high _ ch (by omega)
  obtain ⟨next,jump⟩ := tr.guide hs ch br zero (by omega) (by omega)
  obtain ⟨rd,_,full⟩ := tr.ranked hs h hh ch (by omega) top hr sm
  have mid : entry M 1 (i+m+2) ≠ 0 := by rw [tr.mid];omega
  have bot := (tr.leaf hs).1
  have lt := (((h.rank _ tr.size).2.2 mid).2.1 bot _ jump).trans rd
  rw [upgraded h tr.size (rd.trans hr) mid bot jump] at full
  rw [← Nat.add_assoc]
  exact ⟨next,lt,full⟩

structure IndexBounds (M : Mat) (x b i a m : Nat) : Prop where
  eq : (valuation (M.take b)).v (x+m) = (valuation M).v (a+m)
  le : (valuation (M.take b)).v (x+m) ≤ (valuation M).v (i+m)

theorem IndexBounds.back (hs : standard M) (hv : Prior M)
    (br : HighBranch M x (b-1)) (bl : b < M.length)
    (zero : entry M 2 x = 0)
    (ch : x+m ∈ children M x) (tr : Triple M (x+m)) (len : x+m+3 < b)
    (base : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ot : isOT ((valuation M).v i) = true)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (above : (valuation M).v a < (valuation (M.take b)).v (x+m))
    (e : (valuation M).v (i+m) = add ((valuation M).v i) (Om ((valuation M).v (i+(m+3)))))
    (e' : (valuation M).v (a+m) = add ((valuation M).v a) (Om ((valuation M).v (a+(m+3)))))
    (f : IndexBounds M x b i a (m+3)) : IndexBounds M x b i a m := by
  have := (mem_children ch).1
  obtain ⟨hi,top⟩ := br.high _ ch (by omega)
  obtain ⟨_,jump⟩ := tr.guide hs ch br zero (by omega) (by omega)
  have left := tr.take (by omega : x+m+2 < b)
  obtain ⟨pos,eq⟩ := left.value (Sibling.take hs) (hv _ bl).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      x+m ∈ children _ x)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  rw [left_jump hs hv bl (by omega : x+m+2+1 < b) jump,
    show x+m+2+1 = x+(m+3) by omega] at pos eq
  have good := isOT_psi_zz ((hv _ bl).1.1.ot_v _ (by rw [List.length_take];omega :
    x+(m+3) < (M.take b).length))
  have ome := omega_psi_zz ((z_le _).trans_lt pos).ne' good
  have fix := ab _ good (by rw [ome];exact above.trans_eq eq)
  rw [ome] at fix
  constructor
  · rw [eq,e',← f.eq]
    exact fix.symm
  rw [eq,e]
  refine (add_le_add_right _ ot good base).trans (add_le_add_left _ ?_)
  rcases f.le.lt_or_eq with lt|eq
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  rw [eq];exact le_rfl


#print axioms Triple.read_next
#print axioms IndexBounds.back
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

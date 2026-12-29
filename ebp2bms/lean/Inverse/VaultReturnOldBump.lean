import Inverse.VaultReturnNoVisible

/-! # Any change of a high index needs a bump -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem bump_of_index_change (hs : standard M) (hv : Prior M)
    (hc : c ∈ children M i) (hi : entry M 1 i < entry M 1 c) (hz : entry M 2 c = 1)
    (cu : c < u) (ul : u < M.length)
    (ne : (valuation (M.take u)).v c ≠ (valuation M).v c) :
    c+1 ∈ children M c ∧ col M (c+1) = bump M c := by
  by_contra hn
  have full : ∀ j ∈ children M c, col M j ≠ bump M c :=
    fun j hj eq => hn ⟨first_child hj,before_bump hs hj eq (first_child hj) (mem_children hj).1⟩
  have nil : blocks M (valuation M) c = [] := by
    rw [blocks,List.filter_eq_nil_iff.mpr (fun j hj => by simp [full _ hj]),List.map_nil]
  have old : blocks (M.take u) (valuation (M.take u)) c = [] := by
    rw [blocks,List.filter_eq_nil_iff.mpr _,List.map_nil]
    intro j hj
    rw [children_take,List.mem_filter] at hj
    rw [col_take M (of_decide_eq_true hj.2 : j < u),bump_take M cu]
    simp [full _ hj.1]
  have hp := par1_of_child (mem_children_iff.mp hc).2 hi
  have par : par (M.take u) 1 c = some i := by rw [par_take M 1 _ cu,hp]
  have root := read_prefix hs hv cu (mem_children hc).1 ul.le (.inl par)
  have st := Sibling.take (i:=u) hs
  have vc : c < (M.take u).length := by rw [List.length_take];omega
  have v := (hv _ ul).1.1.ot_v _ ((mem_children hc).1.trans vc)
  apply ne
  rw [subscript (consistent st.1 st.2) vc (by rw [entry_take M 1 cu];omega)
    (by rw [entry_take M 2 cu];omega) par v (by rw [old];simp [Pieces]),
    subscript (consistent hs.1 hs.2) (mem_children hc).2 (by omega) (by omega) hp
      (by rwa [← root]) (by rw [nil];simp [Pieces]),root,nil,old]

theorem HeartGap.next_drop (hs : standard M) (g : HeartGap M x a r (m+1))
    (hl : x+m+1 < M.length) (high : TRIO.le1 M x (x+m)) (hz : entry M 2 (x+m) = 1)
    (ch : a+m+1 ∈ children M (a+m)) (mid : entry M 1 (a+m+1) = entry M 1 (a+m)) :
    x+m+1 ∈ children M (x+m) ∧ entry M 2 (a+m+1) < entry M 2 (x+m+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := g.same.depth (by omega : m < m+1)
  have me := g.same.middle (by omega : m < m+1)
  rw [if_pos high] at me
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have hd := g.drop
  rw [entry_col M (a+(m+1))] at hd
  simp only [heartCol,TRIO.collt,← Nat.add_assoc] at hd
  have h : entry M 0 (x+m) < entry M 0 (x+m+1) := by omega
  have left := mem_children_iff.mpr ⟨hl,par0_next h⟩
  have := X.r0p _ _ (mem_children_iff.mp left).2
  have := X.loc.2.1 _ _ hz left
  exact ⟨left,by split at hd <;> omega⟩


#print axioms bump_of_index_change
#print axioms HeartGap.next_drop
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

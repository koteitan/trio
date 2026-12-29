import Inverse.VaultReturnEarlierBound

/-! # A rewrite past the previous step requires a later child

The last old child on the right is too small to trigger the
rewrite. Every later trigger has the same index as the parent.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.direct_at (H : Data M p) (ctx : Stage M p n rk d j t s true)
    (ha : d+t ∈ children M (d+s)) (hr : Anc0 M (j+s) (j+t)) :
    j+t ∈ children M (j+s) := by
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := g.offset H.std
  have h₀ := (g.same s ctx.within).1
  have h₁ := (g.same s ctx.within).2.1
  have ha' := (mem_children_iff.mp ha).2
  have := X.r0p _ _ ha'
  have := X.r1s _ _ ha'
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have := anc0_e0_lt hr (by omega)
  have hu : j+t ∈ children M (j+s) := by
    obtain ⟨b,hb,hb'⟩ := child_toward hr (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hb).2
    by_cases e : b = j+t
    · rwa [← e]
    have := anc0_e0_lt hb' e
    omega
  exact hu


theorem Breach.next (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : Breach M d j t s) :
    ∃ k, Immediate M (j+s) k ∧ (valuation M).v k = (valuation M).v (j+s) ∧
      beforeLeaf M (d+s) (d+t) ≤ (valuation M).o k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨A,c,he,gt⟩ := bad.last
  obtain ⟨L,R,hL,hR,common,_⟩ := Chain.align_kids H.std hv g ctx.within he
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  obtain ⟨ho,hkids⟩ := output h hh hr ctx.small
  have hrow : Row (kids M (j+s)) := by
    refine ⟨?_,hh _ hr ctx.small⟩
    intro x hx
    obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hx
    exact hkids v hm
  let P := A.map (valuation (M.take (d+t+1))).o
  let X := (valuation M).o (shk d (j-d) c)
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  have hcl := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at hcl
  obtain ⟨hot,w,b,eb⟩ := single_o cons valid (by rw [List.length_take];omega :
    c < (M.take (d+t+1)).length)
  have hleft : kids (M.take (d+t+1)) (d+s) =
      P ++ psi w b z :: L.map (valuation (M.take (d+t+1))).o := by
    rw [Divergence.kids,hL,List.map_append,List.map_cons,eb]
  have hright : kids M (j+s) = P ++ X :: R.map (valuation M).o := by
    rw [Divergence.kids,hR,List.map_append,List.map_cons,← common]
  have left : Row (P ++ [psi w b z]) := by
    have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons valid hl
    rw [hleft,← List.singleton_append,← List.append_assoc] at row
    exact initial_row row
  have sz : P.length+1 = (CL (M.take (j+t)) (j+s)).length := by
    simp [P,g.cl_length ctx.within,he]
  have form : beforeLeaf M (d+s) (d+t) = psi ((valuation M).v (j+s))
      (step ((valuation M).v (j+s)) (spArg ((valuation M).v (j+s)) z (sumN P)) w b z) z := by
    unfold beforeLeaf
    dsimp only
    rw [he,List.map_append,List.map_singleton,eb,← bad.equal,
      (row_append (a:=(valuation M).v (j+s)) left).2,sumN_single (left.1 _
        (List.mem_append_right _ List.mem_cons_self)).1]
    rfl
  rw [eb] at gt hot
  have test : ∃ a y, psi a y z ∈ X :: R.map (valuation M).o ∧
      spArg ((valuation M).v (j+s)) z (sumN P) < y ∧
      (valuation M).v (j+s) ≤ a ∧ a < w ∧
      step ((valuation M).v (j+s)) (spArg ((valuation M).v (j+s)) z (sumN P)) w b z ≤ y := by
    by_contra! no
    apply bad.reaches.not_gt
    rw [form,ho]
    apply psi_lt_psi_z_iff.mpr
    refine .inr ⟨rfl,?_⟩
    rw [hright] at hrow
    obtain ⟨tail,eq⟩ := row_append (a:=(valuation M).v (j+s)) hrow
    change spArg _ z (sumN (kids M (j+s))) < _
    rw [hright,eq]
    exact smaller hot (of_first tail gt no) tail.1
  obtain ⟨a,y,hm,hy,sub,lt,big⟩ := test
  have need : Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
      (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) :=
    .rewrite P _ _ X w b a y sz hleft hright gt hm hy sub lt big
  have hu := ctx.direct_at H bad.child (ctx.need_path H hv h hh need)
  rcases List.mem_cons.mp hm with e|hm
  · rw [← e] at hright
    exact (ctx.old_trigger H hv h hh hu sz hleft hright ((z_le _).trans_lt hy) lt).elim
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp hm
  have hkm : k ∈ CL M (j+s) := by simp [hR,hk]
  have hle : j+t ≤ k := by
    by_contra! hlt
    have earlier := cl_earlier hu hkm hlt
    have eq := g.cl (by omega : d ≤ d+s) (by omega)
    rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,he] at eq
    rw [eq,List.map_append,List.map_singleton] at earlier
    have order := cl_sorted M (j+s)
    rw [hR,← List.singleton_append,← List.append_assoc] at order
    exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _ earlier _ hk)
  have child := cl_mem_children hkm
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hkm).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have hk' := (mem_children child).2
  have out := (output h hh hk' (rank.trans ctx.small)).1
  rw [ek] at out
  have ea := (psi.inj out).1
  have low := RowCut.new_low H.std g ctx.within bad.child bad.zero child hle
  have := bad.rise
  have := (g.same s ctx.within).2.1
  have le : entry M 1 k ≤ entry M 1 (j+s) := by omega
  have eq := le_antisymm (ea.trans_le (ctx.lower_tail H h hh bad.bottom hkm le)) sub
  have mid := le.antisymm (le_of_not_gt fun lt =>
    (child_below_parent H h hh ctx.prior child ((h.rank _ hk').1.trans rank) ctx.small lt).ne
      (ea.symm.trans eq))
  refine ⟨k,⟨child,mid.symm,bad.bottom,of_not_not fun hn => le.not_gt (row_two H.std hkm hn)⟩,
    ea.symm.trans eq,?_⟩
  rw [ek,eq,form]
  exact psi_le_psi_arg big

#print axioms Breach.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

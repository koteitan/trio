import Inverse.VaultReturnOverrun

/-! # A rewrite of the preceding step can also come from a raised child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def oldArg (M : Mat) (x a : Nat) :=
  t2B ((valuation (M.take (a+1))).v x) (valuation (M.take (a+1))) (CL (M.take a) x)

structure LateHit (M : Mat) (d j t s k : Nat) : Prop where
  child : k ∈ CL M (j+s)
  later : j+t ≤ k
  raised : entry M 1 k = entry M 1 (j+s)+1
  bottom : entry M 2 k = 0
  reaches : oldArg M (d+s) (d+t) ≤ argAt M k

theorem Overrun.next (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : Overrun M d j t s) :
    (∃ k, LateHit M d j t s k) ∨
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
  rcases ctx.new_shape H bad.child child hle with le|⟨raised,hz⟩
  case inr =>
    left
    refine ⟨k,hkm,hle,raised,hz,?_⟩
    have arg : beforeLeaf M (d+s) (d+t) =
        psi ((valuation M).v (j+s)) (oldArg M (d+s) (d+t)) z := by
      rw [beforeLeaf,oldArg,bad.equal]
      rfl
    rw [arg] at form
    have arg' : y = argAt M k := (psi.inj out).2.1
    rw [← arg',(psi.inj form).2.1]
    exact big
  right
  have eq := le_antisymm (ea.trans_le (ctx.lower_tail H h hh bad.bottom hkm le)) sub
  have mid := le.antisymm (le_of_not_gt fun lt =>
    (child_below_parent H h hh ctx.prior child ((h.rank _ hk').1.trans rank) ctx.small lt).ne
      (ea.symm.trans eq))
  refine ⟨k,⟨child,mid.symm,bad.bottom,of_not_not fun hn => le.not_gt (row_two H.std hkm hn)⟩,
    ea.symm.trans eq,?_⟩
  rw [ek,eq,form]
  exact psi_le_psi_arg big

#print axioms Overrun.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

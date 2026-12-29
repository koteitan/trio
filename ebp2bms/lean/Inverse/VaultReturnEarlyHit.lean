import Inverse.VaultReturnEarly

/-! # Detect a raised return even if the left argument gains another term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure EarlyHit (M : Mat) (d j t s q c k : Nat) : Prop where
  last : ∃ A, CL (M.take (d+t)) (d+s) = A ++ [c]
  child : k ∈ CL M (j+s)
  later : shk d (j-d) q ≤ k
  raised : entry M 1 k = entry M 1 (j+s)+1
  lower : (valuation M).v k < (valuation (M.take (d+t+1))).v c
  reaches : oldArg M (d+s) (d+t) ≤ argAt M k
  form : ∃ b e, isOT (psi ((valuation (M.take (d+t+1))).v c) b z) = true ∧
    oldArg M (d+s) (d+t) = step ((valuation M).v (j+s)) e
      ((valuation (M.take (d+t+1))).v c) b z

set_option maxHeartbeats 900000 in
theorem Early.next (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (bad : Early M d j t s q) :
    (∃ c k, EarlyHit M d j t s q c k) ∨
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
  have hcm : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨u,ev⟩ := o_psi_sub cons hcm
  rw [sf_ot (valid.ot_v _ hcm),eb] at ev
  have ew := (psi.inj ev).1
  have le := bad.branch.leftward hc
  have := (mem_children (cl_mem_children hc)).1
  have := bad.branch.old
  rcases List.mem_cons.mp hm with e|hm
  · have hstart := (ctx.slot hv h he).1
    have hsmall := (ctx.slot hv h he).2
    have child := cl_mem_children hstart
    have out := (output h hh (mem_children child).2 (hsmall.trans ctx.small)).1
    change psi a y z = (valuation M).o (shk d (j-d) c) at e
    rw [← e] at out
    obtain ⟨ea,ey,_⟩ := psi.inj out
    have ne : CL M (shk d (j-d) c) ≠ [] := by
      intro hem
      rw [hem] at ey
      exact ((z_le _).trans_lt hy).ne ey.symm
    have old : CL (M.take (j+t)) (shk d (j-d) c) ≠ [] := by
      by_contra hem
      have neq : CL M (shk d (j-d) c) ≠ CL (M.take (j+t)) (shk d (j-d) c) :=
        by rw [hem];exact ne
      have anc := growing_list H.std hv (by rw [shk,if_pos (by omega)];omega) g.size neq
      have lt' : shk d (j-d) c < shk d (j-d) q := by
        rw [shk,if_pos (by omega),shk,if_pos (by omega)];omega
      exact not_anc_sib child (bad.branch.right g).1 lt'.ne
        (anc_between anc _ lt'.le (by rw [shk,if_pos (by omega)];omega))
    exact (lt.ne ((ea.trans (Chain.old_index H.std hv g hc old)).trans ew.symm)).elim
  obtain ⟨k,hk,ek⟩ := List.mem_map.mp hm
  have hkm : k ∈ CL M (j+s) := by simp [hR,hk]
  have hle : shk d (j-d) q ≤ k := by
    apply bad.branch.tail g hv _ hk
    have eq := g.cl (by omega : d ≤ d+s) (by omega)
    rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,he] at eq
    rw [eq,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,hR]
  have child := cl_mem_children hkm
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hkm).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have hk' := (mem_children child).2
  have out := (output h hh hk' (rank.trans ctx.small)).1
  rw [ek] at out
  have ea := (psi.inj out).1
  rcases le_or_gt (entry M 1 k) (entry M 1 (j+s)) with le|high
  case inr =>
    have := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp child).2
    have arg : beforeLeaf M (d+s) (d+t) =
        psi ((valuation M).v (j+s)) (oldArg M (d+s) (d+t)) z := by
      rw [beforeLeaf,oldArg,bad.equal]
      rfl
    rw [arg] at form
    have arg' : y = argAt M k := (psi.inj out).2.1
    refine .inl ⟨c,k,⟨A,he⟩,hkm,hle,by omega,(ea.symm.trans_lt lt).trans_eq ew,?_,
      b,spArg ((valuation M).v (j+s)) z (sumN P),?_,?_⟩
    · rw [← arg',(psi.inj form).2.1];exact big
    · rwa [← ew]
    rw [← ew];exact (psi.inj form).2.1
  right
  have eq := le_antisymm (ea.trans_le (ctx.lower_tail H h hh bad.branch.bottom hkm le)) sub
  have mid := le.antisymm (le_of_not_gt fun lt =>
    (child_below_parent H h hh ctx.prior child ((h.rank _ hk').1.trans rank) ctx.small lt).ne
      (ea.symm.trans eq))
  refine ⟨k,⟨child,mid.symm,bad.branch.bottom,of_not_not fun hn => le.not_gt (row_two H.std hkm hn)⟩,
    ea.symm.trans eq,?_⟩
  rw [ek,eq,form]
  exact psi_le_psi_arg big

#print axioms Early.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

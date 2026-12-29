import Inverse.VaultReturnInnerCases

/-! # Bounds at the first child inside a pair with equal subscripts -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem guarded_argument (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (guard : TRIO.le1 M b i) (bi : b < i) (first : i+1 ∈ children M i)
    (low : entry M 1 (i+1) ≤ entry M 1 b)
    {W : T} (ot : isOT W = true) (lt : (valuation M).v b < W) :
    t2B ((valuation M).v i) (valuation M) (CL M i) < Om W := by
  have hi := guard.2.1
  have strict := strict_guard h guard bi.ne' ((h.rank _ hi).1.trans hr)
  have mid := (le1_window hi (row_one guard)).mp guard i (row_one guard) (.refl _) bi.ne'
  have ho := (output h hh hi hr).2
  unfold t2B
  change _ < step ((valuation M).v i) z W z z
  refine smaller (isOT_psi_zz ot) ?_ (List.forall_mem_map.mpr ho)
  intro s y' hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  have child := cl_mem_children hj
  have jl := (mem_children child).2
  have small := rank_at_child h hj
  have jl' := (child_mid H.std first child (mem_children child).1).trans low
  have upper := child_ceiling H h hh prev guard child ((h.rank _ jl).1.trans small) hr (by omega) jl'
  have e := (output h hh jl (small.trans hr)).1
  rw [he] at e
  obtain ⟨rfl,rfl,_⟩ := psi.inj e
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt lt)),fun _ ge _ => (strict.not_ge (ge.trans upper)).elim⟩

structure InnerFloor (M : Mat) (x b a l : Nat) : Prop where
  left : x+l+1 ∈ CL (M.take b) (x+l)
  right : a+l+1 ∈ CL M (a+l)
  floor : Om ((valuation (M.take b)).v (x+l+1)) ≤ t2B ((valuation M).v (a+l)) (valuation M) (CL M (a+l))
  same : (valuation M).v (a+l) = (valuation (M.take b)).v (x+l)
  size : b < M.length

theorem GrandInner.floor (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (high : entry M 1 (x+l) = entry M 1 x+1)
    (inner : GrandInner M x b a u m l) : InnerFloor M x b a l := by
  obtain ⟨lc,_,old,mem⟩ := y.grands H.std f high
  have := f.len
  have := f.size
  have st := Sibling.take (i:=b) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have xl : x+l < (M.take b).length := by rw [List.length_take];omega
  have first := child_of_grand st (by rw [entry_take M 2 (by omega),lc.zero] : entry (M.take b) 2 (x+l) = 0)
    (anc0_to_take (anc0_of_child (cl_mem_children inner.left)) (by omega)) (by rw [List.length_take];omega)
  have sub := inner.same.trans inner.sub.symm
  refine ⟨first,inner.right,(counted_floor cons good first).trans ?_,sub,f.size⟩
  have rank := (rank_at_child h mem).trans ((rank_at_child h f.right).trans hr)
  have le := y.high
  rw [(output h hh (mem_children (cl_mem_children mem)).2 rank).1,o_cl_eq cons good xl,← sub] at le
  rw [← sub]
  exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))

theorem InnerFloor.low (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true (a+l))) (hr : rk true (a+l) < rk true n)
    (f : InnerFloor M x b a l) (guard : TRIO.le1 M q (a+l)) (lt : q < a+l)
    (low : entry M 1 (a+l+1) ≤ entry M 1 q) :
    (valuation (M.take b)).v (x+l+1) ≤ (valuation M).v q := by
  by_contra! gt
  exact f.floor.not_gt (guarded_argument H h hh prev hr guard lt (cl_mem_children f.right)
    low ((hv _ f.size).1.1.ot_v _ (mem_children (cl_mem_children f.left)).2) gt)



theorem InnerFloor.no_rise (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true (a+l))) (hr : rk true (a+l) < rk true n)
    (f : InnerFloor M x b a l) (bot : entry M 2 (a+l) = 0)
    (left : entry M 1 (x+l) < entry M 1 (x+l+1))
    (alt : entry M 1 (a+l+1) ≤ entry M 1 (a+l) ∨
      entry M 2 (a+l+1) < entry M 2 (x+l+1)) : False := by
  have st := Sibling.take (i:=b) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have ch := cl_mem_children f.left
  obtain ⟨lt,len⟩ := mem_children ch
  have hi := lt.trans len
  have hl := (mem_children (cl_mem_children f.right)).1.trans (mem_children (cl_mem_children f.right)).2
  have ot := good.ot_v _ len
  have := len
  rw [List.length_take] at this
  have mid : entry (M.take b) 1 (x+l) < entry (M.take b) 1 (x+l+1) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact left
  have hp := par1_of_child (mem_children_iff.mp ch).2 mid
  obtain ⟨rk',rank⟩ := rk_std st.1 st.2
  apply f.floor.not_gt
  rcases alt with low|drop
  · have level : Level M (a+l) := ⟨bot,fun _ hc =>
      (child_mid H.std (cl_mem_children f.right) hc (mem_children hc).1).trans low⟩
    apply level.argument H h hh ot hl hr prev
    rw [f.same]
    exact v_par1_lt cons good rank _ _ _ le_rfl len (by omega) hp
  have ready : Ready (M.take b) (valuation (M.take b)) rk' (x+l) :=
    ⟨cons,rank,hi,fun _ h _ => good.ot_v _ h,fun _ h _ => good.ot_o _ h⟩
  have := H.inv.z2 (x+l+1)
  have mn := ready.minimum f.left (by omega) (by rw [entry_take M 2 (by omega : x+l+1 < b)];omega)
  rw [hp] at mn
  apply (thin_of_first H.std bot (by omega)).argument H h hh ot hl hr prev
  rw [f.same]
  exact mn

#print axioms InnerFloor.no_rise
#print axioms GrandInner.floor
#print axioms InnerFloor.low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

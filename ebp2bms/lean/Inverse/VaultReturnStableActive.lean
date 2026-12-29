import Inverse.VaultReturnStablePosition

/-! # A new right child alone cannot overcome a direct left child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T} {l : Nat} {D F : List Nat}

theorem StableSlot.active (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (st : StableSlot M (d+s) (d+t+1) i k a u m)
    (f : StableFrame M (d+s) (d+t+1) a (r+1) u m)
    (y : StableTail M (d+s) (d+t+1) a u m l D F) :
    Anc0 M (d+s+l) (d+s+u) ∨
      (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l) := by
  rcases (y.low.trans y.high).lt_or_eq with lt|same
  · exact .inr lt
  left
  rcases y.position H.std hv f same with path|⟨j',leaf,bot,ch,mem,late,bound⟩
  · exact path
  obtain ⟨b,gd,low,gt⟩ := st.leaf_guard H hv ht h hh ctx rise eq last v hz gap slot f leaf bot ch
  have := slot.inside
  have := v.len
  have := f.size
  have := gap.size
  have top := (f.target.high _ (cl_mem_children slot.second) (by omega)).1
  have path := last.path.move last.toVisit
  have rank := (rank_at_child h slot.second).trans_le path.rank
  have sm := rank.trans ctx.small
  have cp := cl_mem_children slot.second
  have sub := le1_par1_up gd (par1_of_child (mem_children_iff.mp cp).2 (by omega)) (mem_children cp).2
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have le := (child_mid H.std ch child late).trans low
  have ba : entry M 1 b ≤ entry M 1 a := by
    by_cases e : b = a
    · rw [e]
    exact ((le1_window gd.2.1 (row_one gd)).mp gd a (row_one gd) (.refl _) (Ne.symm e)).le
  have upper := child_ceiling H h hh (fun nn lt => ctx.prior nn (lt.trans rank)) sub child
    ((h.rank _ kl).1.trans rk') sm (by omega) le
  have st' := Sibling.take (i:=d+t+1) H.std
  apply (bound.not_gt _).elim
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st'.1 st'.2) (hv _ f.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt gt))

theorem StableTail.low_path (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (y : StableTail M x b a u m l D F)
    (slot : OldSlot M x b i k a u m E)
    (low : entry M 1 (x+l) ≤ entry M 1 x)
    (alt : Anc0 M (x+l) (x+u) ∨
      (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)) :
    Anc0 M (a+l) (a+u-1) := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  obtain ⟨A,ea,er,_⟩ := y.old
  have lc : x+l ∈ CL (M.take (x+u)) (x+m) := by simp [ea]
  have rc : a+l ∈ CL (M.take (a+u)) (a+m) := by simp [er]
  have top := (f.source.high _ f.left (by omega)).2
  have top' := (f.target.high _ (cl_mem_children f.right) (by omega)).2
  obtain ⟨_,ll,_⟩ := old_zero hs top lc
  obtain ⟨rc',rl,_⟩ := old_zero hs top' rc
  have := (mem_children rc').1
  have := slot.pos
  rcases alt with path|inc
  · have l' : l ≤ u-1 := by omega
    have := f.gap.same.depth (by omega : u-1 < u)
    rw [show a+u-1 = a+(u-1) by omega]
    exact (f.gap.same.ancestor (by omega) l' this).mp (anc_between path _ (by omega) (by omega))
  obtain ⟨B,eb⟩ := grew_last hs hv al.le
    (by rw [entry_take M 2 (by omega),top'];decide) (cl_mem_children rc) (.refl _) rl inc
  have suffix (j) (lt : a+l ≤ j) (le : j < a+u) (path : Anc0 M (a+m) j) :
      Anc0 M (a+l) j :=
    anc0_of_take (anc0_last_child (show (children (M.take (a+u)) (a+m)).getLast? = some (a+l)
      by simp [eb]) (anc0_to_take path le) lt (by rw [List.length_take];omega))
  have high : entry M 1 (a+l) ≤ entry M 1 a := by
    have := f.gap.same.base f.gap.pos (by omega)
    have := f.gap.same.middle (by omega : l < u)
    split at this <;> omega
  apply suffix _ (by omega) (by omega)
  apply last_path hs al f.target (cl_mem_children f.right) rl (anc0_of_child rc') high suffix
  obtain ⟨R,e⟩ := slot.right
  have ord := cl_sorted (M.take (a+u)) a
  rw [e] at ord ⊢
  intro j hj
  rcases List.mem_append.mp hj with mem|mem
  · exact ((List.pairwise_append.mp ord).2.2 _ mem _ List.mem_cons_self).le
  rw [List.mem_singleton.mp mem]


#print axioms StableSlot.active
#print axioms StableTail.low_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

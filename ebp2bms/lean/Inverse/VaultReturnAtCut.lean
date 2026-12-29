import Inverse.VaultReturnMovedMiddle

/-! # Classification of a reversal already present before the first differing column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L B P : List T} {w : T}

structure BeforeCut (M : Mat) (i k a t : Nat) (P : List T) (w : T) : Prop where
  miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)
  longer : 2 < t
  slot : ∃ D c, CL (M.take (i+t)) i = D ++ [c] ∧ D.length = P.length ∧ c < k ∧
    (valuation M).v a < (valuation (M.take (i+t))).v c ∧
    (valuation (M.take (i+t))).o c < w ∧
    w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+t))).o c) ∧
    ShiftCase (M.take (i+t)) i c ((valuation M).v a) w P

theorem LastRise.at_cut (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n) (prev : Before M p rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i)
    (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) : BeforeCut M i k a t P w := by
  obtain ⟨D,c,he,dl,ck,lo,low,big⟩ := last.full_level H hv h hh hy hr v ge miss
  have := v.long
  have := v.finish.size
  have := last.heart.before
  have cut : i+t < M.length := by omega
  have st := Sibling.take (i:=i+t) H.std
  have good := (hv _ cut).1.1
  have len : i+t-1+1 = (M.take (i+t)).length := by rw [List.length_take];omega
  have sm := last.path.rank.trans_lt hr
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have abs : Absorbs ((valuation M).v i) ((valuation M).v a) := by
    have le := last.ge
    rw [last.value] at le ⊢
    rcases child_increment H h hh (fun nn h' => prev nn (h'.trans_le last.path.rank))
        sm last.heart.zero last.child le with eq|⟨S,eq⟩
    · rw [eq];exact fun _ _ _ => rfl
    rw [eq];exact fun _ _ h' => add_omega_absorb h'
  have hc : c ∈ CL (M.take (i+t)) i := by simp [he]
  have child := cl_mem_children hc
  have child' := child
  rw [children_take,List.mem_filter] at child'
  have ci := (mem_children child).1
  have cl : c < i+t := of_decide_eq_true child'.2
  obtain ⟨mid,top⟩ := v.source.high _ child'.1 (by omega)
  have root := read_prefix H.std hv cl ci cut.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp child'.1).2 (by omega)))
  have path := anc0_to_take v.source.path (by omega : i+t-1 < i+t)
  have shape := shift_case st good path len
    (by rw [entry_take M 2 (by omega),last.heart.zero]) he dl
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) (h.sub _ last.size sa)
    (by rwa [root]) (by rwa [root]) lo low (by rwa [root])
  refine ⟨miss,?_,D,c,he,dl,ck,lo,low,big,shape⟩
  rcases shape with ⟨_,_,u,j,hu,_⟩|⟨_,j,hj,_⟩
  · obtain ⟨_,_⟩ := mem_children hu
    omega
  obtain ⟨_,_⟩ := mem_children (cl_mem_children hj)
  omega


#print axioms LastRise.at_cut
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

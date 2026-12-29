import Inverse.VaultReturnMovingTriple

/-! # A large exit with a moving subscript continues through a triple -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {U : T}

theorem ExitPoint.level_gap (hs : standard M) (hv : Prior M)
    (f : ExitPoint M i d c) (zero : entry M 2 i = 0) (br : HighBranch M i (b-1))
    (cb : c+1 < b) (bl : b < M.length)
    (lt : (valuation (M.take b)).v i < U) (ab : Absorbs ((valuation (M.take b)).v i) U)
    (hi : U < (valuation (M.take b)).v c) :
    LevelGap ((valuation (M.take b)).v i) U ((valuation (M.take b)).v c) := by
  have := f.path.le
  obtain ⟨mid,top⟩ := br.high _ f.child (by omega)
  by_cases on : Anc0 M d (c+1)
  · rw [left_jump hs hv bl cb (f.jump hs zero mid top (by omega) on)] at hi ⊢
    exact br.level hs hv bl lt.le (fun _ _ _ => rfl) ab f.child (by omega) hi
  have := (mem_children f.child).1
  have hc : c+1 ∈ children M i := by
    rw [← Nat.add_sub_of_le (show i ≤ c by omega)]
    apply branch_boundary (x:=i) (m:=d-i) (l:=c-i)
    all_goals simp only [Nat.add_sub_of_le (show i ≤ d by omega),
      Nat.add_sub_of_le (show i ≤ c by omega)]
    · exact f.child
    · exact f.path
    · exact anc_between br.path _ (by omega) (by omega)
    · omega
    exact on
  obtain ⟨m',t'⟩ := br.high _ hc (by omega)
  rw [left_jump hs hv bl cb (f.forward hs zero hc m' t')] at hi ⊢
  exact br.level hs hv bl lt.le (fun _ _ _ => rfl) ab hc cb hi

structure MovingExit (M : Mat) (i b t d c : Nat) (U : T) : Prop where
  ex : BranchExit (M.take t) i d c
  high : U < (valuation (M.take b)).v c
  move : shf ((valuation (M.take b)).v i) U ((valuation (M.take t)).v c) ≠ (valuation (M.take t)).v c
  big : (valuation (M.take b)).v c ≤ shf ((valuation (M.take b)).v i) U ((valuation (M.take t)).v c)

theorem MovingExit.step (hs : standard M) (hv : Prior M)
    (f : MovingExit M i b t d c U) (zero : entry M 2 i = 0) (br : HighBranch M i (b-1))
    (tb : t < b) (bl : b < M.length) (ot : isOT U = true)
    (lt : (valuation (M.take b)).v i < U) (ab : Absorbs ((valuation (M.take b)).v i) U) :
    Triple (M.take t) (c+1) ∧ c+1 ∈ children M i ∧ upg M c = some (c+1) := by
  obtain ⟨dc,ct,path,par,bot,out⟩ := f.ex.span
  have ch := f.ex.child
  rw [children_take,List.mem_filter] at ch
  have pt : ExitPoint M i d c := ⟨ch.1,path,par,bot⟩
  have := (mem_children ch.1).1
  have gap := pt.level_gap hs hv zero br (by omega) bl lt ab f.high
  have md := (br.high _ ch.1 (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch.1).2 (by omega)
  have root := read_prefix hs hv (by omega : d < t) (mem_children ch.1).1 (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← read_prefix hs hv (by omega : d < b) (mem_children ch.1).1 bl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))] at root
  have st := Sibling.take (i:=t) hs
  have good := (hv _ (tb.trans bl)).1.1
  have more := gap.next st good f.ex root ot lt f.big
  rw [List.length_take] at more
  obtain ⟨hc,jump⟩ := out (by omega) (by omega)
  obtain ⟨mid,top⟩ := br.high _ hc (by omega)
  have big := f.big
  have move := f.move
  rw [left_jump hs hv bl (by omega) jump] at gap big
  rw [left_jump hs hv (tb.trans bl) (by omega) jump] at move big
  refine ⟨?_,hc,jump⟩
  apply gap.moving st good (anc0_to_take (anc_between br.path (t-1) (by omega) (by omega))
    (by omega : t-1 < t)) (by rw [List.length_take];omega) _ _ _ _ root ot lt
    (prior_v_le hs hv (by omega) tb.le bl) move big
  · rw [entry_take M 2 (by omega),zero]
  · rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  rw [entry_take M 2 (by omega),top]


#print axioms MovingExit.step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

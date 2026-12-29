import Inverse.VaultReturnFullShift

/-! # The shifted return level stays strictly below the target -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U S w : T} {L P B : List T}

theorem double_lt (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (eq : U = add V (omega S)) (ot : isOT (omega S) = true)
    (fixed : sh V U (omega S) = omega S)
    (tall : Tall V w) (below : U < lev w) : shf V U U < lev w := by
  obtain ⟨W,hW,_⟩ := tall
  have le := eq.symm.trans_lt (below.trans_eq hW)
  have less : omega S < omega W := lt_of_not_ge fun h => le.not_ge (add_le_add_left _ h)
  calc
    shf V U U = shf V U (add V (omega S)) := congrArg (shf V U) eq
    _ = add U (omega S) := by rw [shf_add v u lt v ot le_rfl,shf_self,fixed]
    _ < add U (omega W) := add_lt_add_left _ less
    _ = lev w := by rw [eq,add_omega_absorb le,← hW]

theorem LastRise.double (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (hl : a+1 < M.length) :
    shf ((valuation M).v i) ((valuation M).v a) ((valuation M).v a) < lev w := by
  have hi := last.heart.before.trans last.size
  have sm := last.path.rank.trans_lt hr
  have si := (h.rank _ hi).1.trans sm
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have vi := h.sub _ hi si
  have va := h.sub _ last.size sa
  have tall := last.tall w (by simp)
  have hc := cl_mem_children last.child
  have mid := last.heart.mid
  have bot := last.heart.bottom
  rcases last.place with rfl|⟨mem,eq,top⟩
  · have add := raised_one H h hc si bot (by omega)
    exact double_lt (S:=z) vi va lt add isOT_one sh_one tall.1 tall.2.above
  have ha := cl_mem_children mem
  have ka := (mem_children ha).1
  have ik := (mem_children hc).1
  let N := M.take (a+1)
  have hs := Sibling.take (i:=a+1) H.std
  have hg := (hv _ hl).1.1
  have path := anc0_to_take last.heart.path (by omega : a < a+1)
  have end' : a+1 = N.length := by unfold N;rw [List.length_take];omega
  have ch : k ∈ children N i := by
    rw [show N = M.take (a+1) from rfl,children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true (by omega)⟩
  have op : topped N k ≠ true := by
    intro e
    have child : a ∈ children (M.take (a+1)) k := by
      rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩
    have ne := e2_of_col (bump_of_topped hs child e)
    rw [entry_take M 2 (by omega)] at ne
    omega
  have fix := frozen H.std hv (by omega : k < a+1) hl.le op
  have root := read_prefix H.std hv (by omega : k < a+1) ik hl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp hc).2 (by omega)))
  have good : Pieces (blocks N (valuation N) k) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent hs.1 hs.2) hg (mem_children hm).2)
  have high : entry N 1 i < entry N 1 k := by
    unfold N;rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  have zero : entry N 2 i = 0 := by unfold N;rw [entry_take M 2 (by omega),last.heart.zero]
  have low := low_blocks hs hg path end' zero ch high op
  have pos : entry N 1 k ≠ 0 := by omega
  have sub := subscript (consistent hs.1 hs.2) (mem_children ch).2 pos
    (by rw [entry_take M 2 (by omega),top];decide)
    (par1_of_child (mem_children_iff.mp ch).2 high)
    (hg.ot_v _ (ik.trans (mem_children ch).2)) good
  change (valuation N).v i = _ at root
  change (valuation N).v k = _ at fix
  rw [fix,root,← last.value] at sub
  rw [root] at low
  exact double_lt vi va lt sub good.ot (fixed_weight vi va lt good low) tall.1 tall.2.above


#print axioms LastRise.double
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

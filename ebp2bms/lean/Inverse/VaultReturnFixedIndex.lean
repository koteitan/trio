import Inverse.VaultReturnLowBlocks

/-! # An upgrade target that contributes to a row has a fixed subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def Absorbs (V U : T) : Prop :=
  ∀ W, isOT W = true → U < add V (omega W) → add U (omega W) = add V (omega W)

variable {V U W : T}

theorem Absorbs.trans (h : Absorbs V U) (le : U ≤ W) (g : Absorbs U W) :
    Absorbs V W := by
  intro X ot lt
  have eq := h _ ot (le.trans_lt lt)
  exact (g X ot (lt.trans_eq eq.symm)).trans eq

theorem open_index (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (op : topped M c ≠ true) (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v c) :
    shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c := by
  have cons := consistent hs.1 hs.2
  have vc := (mem_children hc).2
  have ot := hg.ot_v _ ((mem_children hc).1.trans vc)
  have good : Pieces (blocks M (valuation M) c) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons hg (mem_children h).2)
  have hp := par1_of_child (mem_children_iff.mp hc).2 high
  have eq := subscript cons vc (by omega) (by omega) hp ot good
  rw [eq] at lo ⊢
  rw [shf_add ot u lt ot good.ot le_rfl,shf_self,
    fixed_weight ot u lt good (low_blocks hs hg path end' hz hc high op)]
  exact abs _ (isOT_sumN _ (fun e he => (good.terms e he).1)) lo

theorem fixed_index (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hz : entry M 2 i = 0) (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c)
    (top : entry M 2 c = 1) (op : topped M c ≠ true)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v c) :
    shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c := by
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ children M c, col M x ≠ bump M c := by
    unfold topped at op
    cases e : (children M c).getLast? with
    | none => rw [e] at op;exact (op rfl).elim
    | some x =>
      rw [e] at op
      exact ⟨x,List.mem_of_getLast? e,fun eq => op (decide_eq_true eq)⟩
  have := (mem_children hc).1
  have := (mem_children hx).1
  have hl := (mem_children hx).2
  have st := Sibling.take (i:=x+1) hs
  have path := anc0_to_take ((anc0_of_child hc).trans (anc0_of_child hx)) (by omega : x < x+1)
  have end' : x+1 = (M.take (x+1)).length := by rw [List.length_take];omega
  have valid : Good3 (M.take (x+1)) (valuation (M.take (x+1))) := by
    rcases eq_or_lt_of_le (show x+1 ≤ M.length from hl) with e|h'
    · rw [e,List.take_length];exact hg
    exact (hv _ h').1.1
  have op' : topped (M.take (x+1)) c ≠ true := by
    intro htop
    have hm : x ∈ children (M.take (x+1)) c := by
      rw [children_take,List.mem_filter];exact ⟨hx,decide_eq_true (by omega)⟩
    have eq := bump_of_topped st hm htop
    rw [col_take M (by omega),bump_take M (by omega)] at eq
    exact ne eq
  have fix := frozen hs hv (by omega : c < x+1) hl op'
  have root := read_prefix hs hv (by omega : c < x+1) (by omega : i < c) hl
    (.inl (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp hc).2 high))
  rw [← root,← fix]
  exact open_index st valid path end' (by rw [entry_take M 2 (by omega),hz])
    (by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩ : c ∈ children _ i)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact high)
    (by rw [entry_take M 2 (by omega),top]) op' u (by rwa [root]) (by rwa [root]) (by rwa [fix])


#print axioms fixed_index
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

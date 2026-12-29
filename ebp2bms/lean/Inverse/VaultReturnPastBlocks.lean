import Inverse.VaultReturnPastOutput

/-! # Both weights are evaluated over exactly the same bump grandchildren -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


open BumpAt

theorem blocks_at_cut {ρ : Valn} (hs : standard M) (lt : i < u) (hl : u < M.length)
    (off : ¬ Anc0 M i u) : blocks M ρ i = blocks (M.take u) ρ i := by
  apply unchanged _ lt
  intro new
  obtain ⟨e,hc,_,ha⟩ := new_path hs new lt hl
  exact off ((anc0_of_child hc).trans ha)

theorem PastNode.blocks_left (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : PastNode M x u m l) :
    RowsAt (M.take b) (x+l) = blocks (M.take (x+u)) (valuation (M.take b)) (x+l) := by
  have := pt.old
  have := f.len
  have := f.size
  rw [RowsAt,blocks_at_cut (u:=x+u) (Sibling.take hs) (by omega) (by rw [List.length_take];omega)
    (fun ha => pt.off (anc0_of_take ha)),List.take_take,min_eq_left f.len.le]

def offsetVal (ρ : Valn) (d : Nat) : Valn := ⟨fun i => ρ.o (i+d),fun i => ρ.v (i+d)⟩

theorem BranchMap.blocks_eq {N : Mat} {ρ : Valn} {V U : T} (hs : standard M)
    (link : BranchMap M N i d V U) (ij : i < j) (jl : j < M.length)
    (top : entry M 2 j = 1) :
    blocks N ρ (j+d) = blocks M (offsetVal ρ d) j := by
  rw [blocks,blocks,link.kids _ ij jl,List.filter_map,List.map_map]
  have same : (children M j).filter ((fun c => decide (col N c = Ytosk.bump N (j+d))) ∘ (· + d)) =
      (children M j).filter (fun c => decide (col M c = Ytosk.bump M j)) := by
    apply List.filter_congr
    intro c hc
    have eq : col N (c+d) = Ytosk.bump N (j+d) ↔ col M c = Ytosk.bump M j := by
      refine ⟨fun h => ?_,link.bump _ ij jl _ hc⟩
      by_contra ne
      have ht : entry N 2 (c+d) = 1 := e2_of_col h
      rw [link.bot _ (ij.trans (mem_children hc).1) (mem_children hc).2,nonbump_zero hs top hc ne] at ht
      contradiction
    simp only [Function.comp_apply,eq]
  rw [same]
  apply List.map_congr_left
  intro c h
  have := mem_children (List.mem_filter.mp h).1
  rw [Function.comp_apply,link.kids _ (ij.trans this.1) this.2,List.map_map]
  rfl

theorem PastNode.blocks_right (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : PastNode M x u m l) (top : entry M 2 (x+l) = 1) :
    RowsAt M (a+l) = blocks (M.take (x+u)) (offsetVal (valuation M) (a-x)) (x+l) ∧
    RowsAt (M.take (a+u)) (a+l) =
      blocks (M.take (x+u)) (offsetVal (valuation (M.take (a+u))) (a-x)) (x+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := (mem_children f.left).1
  have := pt.path.le
  have eq (ρ) := f.link.blocks_eq (ρ:=ρ) (Sibling.take hs) (by omega : x < x+l)
    (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),top])
  rw [RowsAt,RowsAt,blocks_at_cut hs (by omega : a+l < a+u) f.gap.size
    (fun ha => pt.off (high_ancestor f.gap pt.old ha))]
  have he : x+l+(a-x) = a+l := by omega
  exact ⟨by simpa only [he] using eq (valuation M),by simpa only [he] using eq (valuation (M.take (a+u)))⟩


#print axioms PastNode.blocks_right
#print axioms PastNode.blocks_left
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

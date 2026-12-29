import Inverse.VaultReturnRevalueExit

/-! # Bounds throughout a nested branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem Layer.cut_guard (v : Layer M x y u) (xj : x ≤ j) (jl : j < x+u) :
    TRIO.le1 (M.take (x+u)) x j ↔ TRIO.le1 (M.take (y+u)) y (j+(y-x)) := by
  have := v.before
  have := v.size
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le xj
  rw [take_guard (by omega) (by omega),take_guard (by omega) (by omega),
    show x+q+(y-x)=y+q by omega]
  exact v.guard (by omega : q < u) (Nat.zero_le q)

theorem StrictWindow.floor (hs : standard M) (hv : Prior M)
    (start : StrictWindow M x b y t) (le : u ≤ t) (long : 1 < u)
    (map : BranchStep M y a u ((valuation M).v y) ((valuation M).v a))
    (oa : isOT ((valuation M).v a) = true) (ge : (valuation M).v y ≤ (valuation M).v a)
    (xj : x < j) (jl : j < x+u) (nb : TNB (M.take (x+u)) j) :
    (valuation (M.take (x+u))).o j ≤ (valuation (M.take (a+u))).o (j+(a-x)) ∧
    (valuation (M.take (x+u))).v j ≤ (valuation (M.take (a+u))).v (j+(a-x)) ∧
    (¬ TRIO.le1 (M.take (x+u)) x j →
      Interposed ((valuation (M.take (x+u))).v j) ((valuation (M.take (a+u))).v (j+(a-x)))
        ((valuation (M.take b)).v j)) := by
  have := start.before
  have := start.rightLen
  have path := anc_between start.active _ xj.le (by omega : j ≤ x+t)
  have pair := start.strict _ long le j path jl nb
  obtain ⟨ya,link⟩ := map.explicit
  have sub : j+(y-x) < (M.take (y+u)).length := by rw [List.length_take];omega
  have lt : y < j+(y-x) := by omega
  have iff' := (start.layer.prefix le).cut_guard xj.le jl
  rw [show j+(a-x) = j+(y-x)+(a-y) by omega]
  by_cases gd : TRIO.le1 (M.take (x+u)) x j
  · have guard := iff'.mp gd
    obtain ⟨o,w⟩ := link.high _ lt sub guard
    have good := (hv _ (by omega : y+u < M.length)).1.1
    have above := guard_high (Sibling.take hs) good guard lt
    have oy := good.ot_v y (lt.trans sub)
    rw [start.root hs hv long le] at above oy
    rw [o,w]
    exact ⟨pair.1.le.trans (le_sh oy oa ge (good.ot_o _ sub)),
      pair.2.le.trans (le_shf_self oy oa ge (good.ot_v _ sub) above.le),fun h => (h gd).elim⟩
  obtain ⟨o,w⟩ := link.low _ lt sub (mt iff'.mpr gd)
  rw [o,w]
  exact ⟨pair.1.le,pair.2.le,fun _ => pair.2⟩

theorem InnerEnd.bounds
    (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (start : StrictWindow M x b y t) (le : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (ch : x+m ∈ children (M.take (x+u)) x)
    (fix : (valuation (M.take (a+u))).v (a+m) = (valuation (M.take (x+u))).v (x+m))
    (exit : ∀ q, BranchExit (M.take (x+u)) x (x+m) (x+q) →
      (valuation (M.take (a+u))).v (a+q) ≠ (valuation (M.take (x+u))).v (x+q) →
      (valuation (M.take (a+u))).v (a+q) < (valuation (M.take b)).v (x+q)) :
    BranchBounds M x b a u m := by
  have := start.len
  have := start.before
  have := start.size
  have := v.before
  have := v.long
  have map := (v.maps hs hv h hr start.toInnerStart le last v.long le_rfl).2
  have oa := h.sub _ last.size ((h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt hr)))
  have val := v.revalue hs hv h hr start le last
  have sub : x+u < (M.take b).length := by rw [List.length_take];omega
  have eq : (M.take b).take (x+u) = M.take (x+u) := by rw [List.take_take,min_eq_left (by omega)]
  have br : HighBranch (M.take (x+u)) x (x+u-1) := by
    apply HighBranch.take _ (by omega)
    exact ⟨anc_between start.left.path _ (by omega) (by omega),fun _ hc l => start.left.high _ hc (by omega)⟩
  have xd := (mem_children ch).1
  intro c path lt nb
  suffices FitsO (M.take b) (x+u) (offsetVal (valuation (M.take (a+u))) (a-x)) c ∧
      FitsV (M.take b) (x+u) (offsetVal (valuation (M.take (a+u))) (a-x)) c by
    rwa [FitsO,FitsV,eq] at this
  apply Revalue.control (Sibling.take hs) (prior_part hv b) (hv _ start.size).1.1 sub
    (by rw [eq];exact val) (by rw [eq];exact ch : x+m ∈ children _ x)
    (by rw [eq];exact br) (by rw [eq,entry_take M 2 (by omega),start.zero])
  · rw [eq];simp only [offsetVal,show x+m+(a-x)=a+m by omega,fix]
  · rw [eq]
    intro j path jl nb
    rw [List.length_take] at jl
    have pair := start.floor hs hv le v.long map oa v.ge (xd.trans_le path.le) (by omega) nb
    exact ⟨pair.1,pair.2.1⟩
  · unfold FitsV
    rw [eq]
    intro j path jl nb
    rw [List.length_take] at jl
    exact (start.floor hs hv le v.long map oa v.ge (xd.trans_le path.le) (by omega) nb).2.2
  · rw [eq]
    intro j ex
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (xd.le.trans ex.path.le)
    simpa only [offsetVal,show x+q+(a-x)=a+q by omega] using exit q ex
  · rw [eq];exact anc0_to_take path lt
  · rw [eq,List.length_take];omega
  rwa [eq]


#print axioms InnerEnd.bounds
#print axioms StrictWindow.floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

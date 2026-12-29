import Inverse.VaultReturnLowSuffix

/-! # Common child values before a low child in either of the two copies -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


def LeadingEq (M : Mat) (x b y l q : Nat) :=
  ∃ A D F, CL (M.take b) (x+l) = A ++ (x+q)::D ∧
    CL M (y+l) = A.map (· + (y-x)) ++ (y+q)::F ∧
    (A.map (· + (y-x))).map (valuation M).o = A.map (valuation (M.take b)).o

theorem HighGrand.common (hs : standard M) (hv : Prior M)
    (g : HighGrand M x m l) (ch : LowChild M x (x+l) (x+q))
    (br : HighBranch M x (b-1)) (bl : b < M.length) (len : x+q < b) (yl : y+q < M.length)
    (xy : x < y) (zero : entry M 2 x = 0)
    (link : BranchStep M x y (q+1) ((valuation (M.take b)).v x) ((valuation M).v y))
    (ot : isOT ((valuation M).v y) = true)
    (ge : (valuation (M.take b)).v x ≤ (valuation M).v y)
    (abs : Absorbs ((valuation (M.take b)).v x) ((valuation M).v y))
    (above : (valuation M).v y < (valuation (M.take b)).v (x+m)) :
    LeadingEq M x b y l q := by
  have := (mem_children g.child).1
  have := (mem_children g.leaf).1
  have := (mem_children ch.child).1
  have cut := cl_snoc hs hv ch.child (zero_take ch.child (ch.zero hs ch.child le_rfl) (by omega))
  obtain ⟨_,δ,δy,map⟩ := link
  rw [← Nat.add_assoc,← Nat.add_assoc,show y+q+1 = x+q+1+δ by omega] at map
  have right := map.cl (x+l) (by omega) (by rw [List.length_take];omega)
  rw [cut,List.map_append,List.map_singleton,show x+l+δ = y+l by omega,show x+q+δ = y+q by omega,
    show x+q+1+δ = y+q+1 by omega] at right
  obtain ⟨F,ef,fr,_⟩ := extend hs hv (by omega : y+q+1 ≤ M.length) right
  obtain ⟨D,ed,fl,_⟩ := extend (Sibling.take (i:=b) hs) (prior_part hv b)
    (by rw [List.length_take];omega : x+q+1 ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left len,cut] :
      CL ((M.take b).take (x+q+1)) (x+l) = CL (M.take (x+q)) (x+l) ++ [x+q])
  rw [List.take_take,min_eq_left len] at fl
  refine ⟨_,D,F,ed,by rwa [show y-x = δ by omega],?_⟩
  rw [show y-x = δ by omega,fr,fl,List.map_map,show y+q+1 = x+q+1+δ by omega]
  apply List.map_congr_left
  intro k hk
  have mem : k ∈ CL (M.take (x+q+1)) (x+l) := by rw [cut];exact List.mem_append_left _ hk
  have kl := (mem_children (cl_mem_children mem)).2
  have := (mem_children (cl_mem_children mem)).1
  simp only [Function.comp_apply]
  rcases ge.eq_or_lt with eq|lt
  · by_cases gd : TRIO.le1 (M.take (x+q+1)) x k
    · rw [(map.high _ (by omega) kl gd).1,eq,same_sh ot ((hv _ (by omega : x+q+1 < M.length)).1.1.ot_o _ kl)]
    exact (map.low _ (by omega) kl gd).1
  have hd := zero_take g.leaf g.zero (by omega : x+l < b)
  have nb : topped (M.take b) (x+m) ≠ true := by
    intro e
    exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hd).2).1
      (bump_of_topped (Sibling.take hs) (cl_mem_children hd) e)
  have st := Sibling.take (i:=b) hs
  have fix := fixed_index st (prior_part hv b) (hv _ bl).1.1
    (by rw [entry_take M 2 (by omega),zero] : entry (M.take b) 2 x = 0)
    (show x+m ∈ children (M.take b) x by
      rw [children_take,List.mem_filter];exact ⟨g.child,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega),g.mid];omega)
    (by rw [entry_take M 2 (by omega),g.top]) nb ot lt abs above
  exact eq_before_low hs hv map br len bl zero g.child
    ((anc0_of_child g.leaf).trans (anc0_of_child ch.child)) ch.low lt ot fix
    ⟨_,by omega,zero_take g.leaf g.zero (by omega)⟩ (anc0_of_child g.leaf) mem


#print axioms HighGrand.common
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

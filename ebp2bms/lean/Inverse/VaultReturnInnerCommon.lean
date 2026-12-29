import Inverse.VaultReturnInnerCut

/-! # Earlier children agree at every internal bottom-zero position -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem HighGrand.inner_common (hs : standard M) (hv : Prior M)
    (g : HighGrand M x m l)
    (path : Anc0 M (x+l) (x+z')) (ch : x+q ∈ children M (x+z')) (bot : entry M 2 (x+q) = 0)
    (br : HighBranch M x (b-1)) (bl : b < M.length) (len : x+q+1 < b) (yl : y+q < M.length)
    (xy : x < y) (zero : entry M 2 x = 0)
    (link : BranchStep M x y (q+1) ((valuation (M.take b)).v x) ((valuation M).v y))
    (ot : isOT ((valuation M).v y) = true)
    (ge : (valuation (M.take b)).v x ≤ (valuation M).v y)
    (abs : Absorbs ((valuation (M.take b)).v x) ((valuation M).v y))
    (above : (valuation M).v y < (valuation (M.take b)).v (x+m)) :
    LeadingEq M x b y z' q := by
  have := (mem_children g.child).1
  have := (mem_children g.leaf).1
  have := path.le
  have := (mem_children ch).1
  have cut := cl_snoc hs hv ch (zero_take ch bot (by omega))
  obtain ⟨_,δ,δy,map⟩ := link
  rw [← Nat.add_assoc,← Nat.add_assoc,show y+q+1 = x+q+1+δ by omega] at map
  have right := map.cl (x+z') (by omega) (by rw [List.length_take];omega)
  rw [cut,List.map_append,List.map_singleton,show x+z'+δ = y+z' by omega,show x+q+δ = y+q by omega,
    show x+q+1+δ = y+q+1 by omega] at right
  obtain ⟨F,ef,fr,_⟩ := extend hs hv (by omega : y+q+1 ≤ M.length) right
  obtain ⟨D,ed,fl,_⟩ := extend (Sibling.take (i:=b) hs) (prior_part hv b)
    (by rw [List.length_take];omega : x+q+1 ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left len.le,cut] :
      CL ((M.take b).take (x+q+1)) (x+z') = CL (M.take (x+q)) (x+z') ++ [x+q])
  rw [List.take_take,min_eq_left len.le] at fl
  refine ⟨_,D,F,ed,by rwa [show y-x = δ by omega],?_⟩
  rw [show y-x = δ by omega,fr,fl,List.map_map,show y+q+1 = x+q+1+δ by omega]
  apply List.map_congr_left
  intro k hk
  have mem : k ∈ CL (M.take (x+q+1)) (x+z') := by rw [cut];exact List.mem_append_left _ hk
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
  by_cases gd : TRIO.le1 (M.take (x+q+1)) x k
  case neg => exact (map.low _ (by omega) kl gd).1
  rw [(map.high _ (by omega) kl gd).1]
  have hj := zero_take g.leaf g.zero (by omega : x+l < x+q+1)
  have fixed : shf ((valuation (M.take b)).v x) ((valuation M).v y)
      ((valuation ((M.take b).take (x+q+1))).v (x+m)) =
      (valuation ((M.take b).take (x+q+1))).v (x+m) := by
    rw [List.take_take,min_eq_left len.le,← index_fixed hs hv (by omega) (List.ne_nil_of_mem hj)]
    rw [← index_fixed hs hv bl.le (List.ne_nil_of_mem hd)] at fix
    exact fix
  have kc := cl_mem_children mem
  have nb : TNB (M.take (x+q+1)) k := by
    intro j hp
    rw [(mem_children_iff.mp kc).2] at hp
    cases hp
    exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1
  have := kl
  rw [List.length_take] at this
  rw [children_take,List.mem_filter] at kc
  have inside := (anc0_of_child g.leaf).trans path
  have ci := anc0_to_take (inside.trans (anc0_of_child ch)) (by omega : x+q < b)
  have ki := anc0_to_take (inside.trans (anc0_of_child kc.1)) (by omega : k < b)
  have hold := still_in_branch
    (show x+m ∈ children (M.take b) x by
      rw [children_take,List.mem_filter];exact ⟨g.child,decide_eq_true (by omega)⟩) ci
    (by rw [List.length_take];omega) st (prior_part hv b) (hv _ bl).1.1
    (br.take (by omega)) (by omega) (by rw [entry_take M 2 (by omega),zero])
    ot lt fixed ki (by rw [List.take_take,min_eq_left len.le];exact nb)
    (by rw [List.take_take,min_eq_left len.le];exact gd)
  rw [List.take_take,min_eq_left len.le] at hold
  apply hold.1
  obtain ⟨B,C,he⟩ := List.append_of_mem hk
  rw [he,List.map_append,List.map_append,List.map_cons,List.map_cons] at fl
  exact (prefix_slot fl (by simp)).2.symm


#print axioms HighGrand.inner_common
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

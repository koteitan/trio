import Inverse.VaultReturnSlotMoving

/-! # A moving local reference is an exit from its branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {U : T}

theorem LocalNode.exit_of_move (hs : standard M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (node : LocalNode M i d c) (par : Ytosk.par M 1 c = some i)
    (fix : shf ((valuation M).v i) U ((valuation M).v d) = (valuation M).v d)
    (changed : shf ((valuation M).v i) U ((valuation M).v c) ≠ (valuation M).v c) :
    BranchExit M i d c := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := (mem_children hd).2
  obtain ⟨mid,top⟩ := br.high _ hd (by omega)
  have zero : entry M 2 c = 0 := by
    by_contra h
    have pc := p1r_child X J ((anc0_of_child hd).trans node.inside)
      ((mem_children hd).1.trans_le node.inside.le) par h node.clear
    have eq : d = c := by
      by_contra ne
      exact (mem_children hd).1.not_ge (anc0_par node.inside ne pc).le
    exact changed (eq ▸ fix)
  have id := (mem_children hd).1
  have hl := node.size
  have dc := node.inside
  refine ⟨hd,dc,par,zero,hl,?_⟩
  by_cases last : c+1 = M.length
  · exact .inl last
  right
  have ne : d ≠ c := by rintro rfl;omega
  have same := (par1_facts par).2.2.2 d (anc0_of_child hd) dc id.ne' ne
  have := par1_entry_lt par
  have := dc.le
  have form : col M d = (entry M 0 i+1,entry M 1 c,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hd).2,top,hz,show entry M 1 d = entry M 1 c by omega]
  by_cases deep : entry M 0 i+1 < entry M 0 (c+1)
  · have jump := upg_of_anc_target (by omega : c+1 < M.length) (by omega) zero par
      (par1_of_child (mem_children_iff.mp hd).2 (by omega)) form dc ne deep
    have eq := v_upg_eq (consistent hs.1 hs.2) hl (by omega) zero jump (vOpt_ot hg hl)
      (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
    exact (changed (by rw [eq,fix])).elim
  obtain ⟨k,hk,path⟩ := child_toward (anc_between br.path (c+1) (by omega) (by omega))
    (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = c+1 := by
    by_contra e
    have := anc0_e0_lt path e
    omega
  obtain ⟨high,last'⟩ := br.high _ hk (by omega)
  have hc := par1_of_child (mem_children_iff.mp hk).2 (by omega)
  have eq : col M (c+1) = (entry M 0 i+1,entry M 1 c,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hk).2,last',hz,
      show entry M 1 (c+1) = entry M 1 c by omega]
  refine ⟨hk,?_⟩
  unfold upg
  rw [if_neg (by omega),par]
  exact if_pos ⟨hc,eq⟩






theorem control_local (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hp : p < M.length) (br : HighBranch (M.take p) i x) (end' : x+1 = (M.take p).length)
    (hz : entry (M.take p) 2 i = 0) (hd : d ∈ children (M.take p) i)
    (u : isOT U = true) (lt : (valuation (M.take p)).v i < U)
    (fix : shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v d) = (valuation (M.take p)).v d)
    (control : ∀ q, BranchExit (M.take p) i d q →
      shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v q) ≠ (valuation (M.take p)).v q →
      shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v q) < (valuation M).v q)
    (path : Anc0 (M.take p) d k) (nb : TNB (M.take p) k) (g : TRIO.le1 (M.take p) i k) :
    ShiftGrows M p ((valuation (M.take p)).v i) U k ∧ IndexGrows M p ((valuation (M.take p)).v i) U k := by
  have st := Sibling.take (i:=p) hs
  have good := (hv _ hp).1.1
  obtain ⟨rk,hr⟩ := rk_std st.1 st.2
  have base : ∀ q, LocalNode (M.take p) i d q → par (M.take p) 1 q = some i →
      IndexGrows M p ((valuation (M.take p)).v i) U q := by
    intro q node par _
    by_cases change : shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v q) =
        (valuation (M.take p)).v q
    · exact .inl change
    exact .inr (control q (node.exit_of_move st good br end' hz hd par fix change) change)
  have node := local_guard st good hd path nb g
  have both := local_grow hs hv hg hp hr br.path end' hz hd u lt base (rk true k) k node
  exact ⟨both.1 le_rfl,both.2 (hr k node.size).1.le⟩

#print axioms LocalNode.exit_of_move
#print axioms control_local
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnLocalFix

/-! # A moving child with a fixed index must read through the end of its subtree -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem HighBranch.take (br : HighBranch M i x) (hx : x < b) :
    HighBranch (M.take b) i x := by
  refine ⟨anc0_to_take br.path hx,?_⟩
  intro c hc l
  rw [children_take,List.mem_filter] at hc
  have := (mem_children hc.1).1
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega),entry_take M 2 (by omega)]
  exact br.high c hc.1 l

structure BranchExit (M : Mat) (i d c : Nat) : Prop where
  child : d ∈ children M i
  path : Anc0 M d c
  par : par M 1 c = some i
  bot : entry M 2 c = 0
  size : c < M.length
  out : c+1 = M.length ∨ c+1 ∈ children M i ∧ upg M c = some (c+1)

theorem HighBranch.exit (hs : standard M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (u : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation M).v d) = (valuation M).v d)
    (move : sh ((valuation M).v i) U ((valuation M).o d) ≠ (valuation M).o d) :
    ∃ c, BranchExit M i d c ∧
      shf ((valuation M).v i) U ((valuation M).v c) ≠ (valuation M).v c := by
  have := (mem_children hd).2
  obtain ⟨mid,top⟩ := br.high _ hd (by omega)
  obtain ⟨c,node,hp,zero,changed⟩ := local_boundary hs hg br.path end' hz hd (by omega) u lt fix move
  have X := (sInvXJ_std hs.1 hs.2).1
  have id := (mem_children hd).1
  have hl := node.size
  have dc := node.inside
  refine ⟨c,⟨hd,dc,hp,zero,hl,?_⟩,changed⟩
  by_cases last : c+1 = M.length
  · exact .inl last
  right
  have ne : d ≠ c := by rintro rfl;omega
  have same := (par1_facts hp).2.2.2 d (anc0_of_child hd) dc id.ne' ne
  have := par1_entry_lt hp
  have := dc.le
  have form : col M d = (entry M 0 i+1,entry M 1 c,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hd).2,top,hz,show entry M 1 d = entry M 1 c by omega]
  by_cases deep : entry M 0 i+1 < entry M 0 (c+1)
  · have jump := upg_of_anc_target (by omega : c+1 < M.length) (by omega) zero hp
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
  rw [if_neg (by omega),hp]
  exact if_pos ⟨hc,eq⟩



theorem HighBranch.triple_exit (hs : standard M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v d)
    (move : shf ((valuation M).v i) U ((valuation M).v d) ≠ (valuation M).v d) :
    Triple M d ∧ BranchExit M i d (d+2) ∧
      shf ((valuation M).v i) U ((valuation M).v (d+2)) ≠ (valuation M).v (d+2) := by
  have hl := (mem_children hd).2
  have vi := hg.ot_v _ ((mem_children hd).1.trans hl)
  obtain ⟨high,top⟩ := br.high _ hd (by omega)
  have changed : sh ((valuation M).v i) U ((valuation M).o d) ≠ (valuation M).o d := by
    intro eq
    rw [o_cl_eq (consistent hs.1 hs.2) hg hl,sh_psi_gt (lt.trans lo)] at eq
    exact move (psi.inj eq).1
  have f := triple_of_high hs ((moved_child hs hg br.path end' hz hd (by omega) top u lt abs lo changed).resolve_right
    (fun h => move h.1))
  have dl := f.size
  refine ⟨f,⟨hd,(anc0_of_child f.bumpChild).trans (anc0_of_child f.grand),f.parent hd (by omega),
    (f.leaf hs).1,dl,?_⟩,?_⟩
  · by_cases e : d+2+1 = M.length
    · exact .inl e
    exact .inr (f.guide hs hd br hz (by omega) (by omega))
  obtain ⟨gt,eq⟩ := f.value hs hg hd (by omega) top
  have ot := isOT_psi_zz (hg.ot_v _ dl)
  have eo : omega (Om ((valuation M).v (d+2))) = Om ((valuation M).v (d+2)) :=
    omega_psi_zz ((z_le _).trans_lt gt).ne' ot
  rw [eq] at lo move
  have fix := abs _ ot (by rw [show psi ((valuation M).v (d+2)) z z = Om _ from rfl,eo];exact lo)
  intro same
  apply move
  unfold Om at fix eo ⊢
  rw [eo] at fix
  rw [shf_add vi u lt vi ot le_rfl,shf_self,sh_psi_gt gt,sh_z,same,fix]

#print axioms HighBranch.triple_exit
#print axioms HighBranch.exit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

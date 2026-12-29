import Inverse.VaultReturnThinInduction

/-! # A final descent to the base middle entry freezes the whole branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem fixed_at_low_end (hs : standard M) (hg : Good3 M (valuation M))
    (ch : d ∈ children M i) (link : Anc0 M d c) (size : c+1 = M.length)
    (mid : entry M 1 d = entry M 1 i+1) (top' : entry M 2 d = 1)
    (zero : entry M 2 i = 0) (low : entry M 1 c ≤ entry M 1 i)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation M).v d) = (valuation M).v d)
    (path : Anc0 M d k) (nb : TNB M k) (g : TRIO.le1 M i k) :
    sh ((valuation M).v i) U ((valuation M).o k) = (valuation M).o k := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have id := (mem_children ch).1
  have dc := link.le
  have pd := (mem_children_iff.mp ch).2
  have node := local_guard hs hg ch path nb g
  suffices base : ∀ z, LocalNode M i d z → par M 1 z = some i →
      shf ((valuation M).v i) U ((valuation M).v z) = (valuation M).v z from
    (local_fix hs hg hr ((anc0_of_child ch).trans link) size zero ch u lt base
      (rk true k) k node).1 le_rfl
  intro z node par
  have dz := node.inside.le
  have zl := node.size
  by_cases bot : entry M 2 z = 0
  · have ne : d ≠ z := by rintro rfl;omega
    have zc : z ≠ c := by
      rintro rfl
      exact low.not_gt (par1_entry_lt par)
    have z' := anc_between link (z+1) (by omega) (by omega)
    have := anc0_e0_lt z' (by omega)
    have depth : entry M 0 d = entry M 0 i+1 := X.r0p _ _ pd
    have := par1_entry_lt par
    have := (par1_facts par).2.2.2 d (anc0_of_child ch) node.inside id.ne' ne
    have jump := upg_of_anc_target (by omega : z+1 < M.length) (by omega) bot par
      (par1_of_child pd (by omega)) (by
        rw [col_eq_entries,depth,zero,top',show entry M 1 d = entry M 1 z by omega])
      node.inside ne (by omega)
    have eq := v_upg_eq (consistent hs.1 hs.2) zl (by omega) bot jump (vOpt_ot hg zl)
      (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
    rw [eq];exact fix
  have pc := p1r_child X J ((anc0_of_child ch).trans node.inside)
    (id.trans_le dz) par bot node.clear
  have eq : d = z := by
    by_contra ne
    exact id.not_ge (anc0_par node.inside ne pc).le
  exact eq ▸ fix



theorem eq_before_low (hs : standard M) (hv : Prior M)
    (link : BranchMap (M.take (c+1)) (M.take (c+1+t)) x t ((valuation (M.take b)).v x) U)
    (br : HighBranch M x (b-1)) (len : c < b) (bl : b < M.length)
    (zero : entry M 2 x = 0) (ch : d ∈ children M x) (path : Anc0 M d c)
    (low : entry M 1 c ≤ entry M 1 x)
    (lt : (valuation (M.take b)).v x < U) (ot : isOT U = true)
    (fix : shf ((valuation (M.take b)).v x) U ((valuation (M.take b)).v d) = (valuation (M.take b)).v d)
    (hit : ∃ j, j ≤ c ∧ j ∈ CL (M.take (c+1)) d)
    (anc : Anc0 M d i) (mem : k ∈ CL (M.take (c+1)) i) :
    (valuation (M.take (c+1+t))).o (k+t) = (valuation (M.take (c+1))).o k := by
  have := path.le
  have xd := (mem_children ch).1
  have := anc.le
  have ck := cl_mem_children mem
  have kl := (mem_children ck).2
  have := (mem_children ck).1
  have xk : x < k := by omega
  by_cases gd : TRIO.le1 (M.take (c+1)) x k
  case neg => exact (link.low k xk kl gd).1
  rw [(link.high k xk kl gd).1]
  have ck' := ck
  rw [children_take,List.mem_filter] at ck'
  have : k < c+1 := of_decide_eq_true ck'.2
  obtain ⟨mid,top⟩ := br.high d ch (by omega)
  have st := Sibling.take (i:=c+1) hs
  have old : d ∈ children (M.take (c+1)) x := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix hs hv (by omega : d < c+1) xd (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix hs hv (by omega : d < b) xd bl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  obtain ⟨j,_,hj⟩ := hit
  obtain ⟨R,er⟩ := short_cl hs hv (by omega : c+1 ≤ b) bl.le d
  rw [← index_fixed hs hv bl.le (show CL (M.take b) d ≠ [] by rw [er];exact List.ne_nil_of_mem (List.mem_append_left _ hj)),
    index_fixed hs hv (by omega) (List.ne_nil_of_mem hj),full,← root] at fix
  rw [full,← root] at lt ⊢
  apply fixed_at_low_end st (hv _ (by omega)).1.1 old (anc0_to_take path (by omega))
    (by rw [List.length_take];omega) _ _ _ _ ot lt fix
    (anc0_to_take (anc.trans (anc0_of_child ck'.1)) this) _ gd
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega),mid]
  · rw [entry_take M 2 (by omega),top]
  · rw [entry_take M 2 (by omega),zero]
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact low
  · intro a h
    rw [(mem_children_iff.mp ck).2] at h
    cases h
    exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1



#print axioms fixed_at_low_end
#print axioms eq_before_low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

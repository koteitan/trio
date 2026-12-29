import Inverse.VaultReturnTriple

/-! # The subscript of a three-column branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V : T}

theorem weight_om (ot : isOT V = true) (pos : z < V) : weight [[Om V]] = Om V := by
  have ho : isOT (Om V) = true := isOT_psi_zz ot
  have e : omega (Om V) = Om V := omega_psi_zz pos.ne' ho
  have small : one < Om V := psi_lt_psi_z_iff.mpr (.inl pos)
  have plus : add one (Om V) = Om V :=
    add_eq_right_of_head_lt ((WfT2Exp.head_le_self _).trans_lt small)
  rw [weight,List.map_singleton,power,sumN_single ho,e,
    show [one,Om V] = [one] ++ [Om V] from rfl,sumN_snoc,sumN_single isOT_one,plus,sf_ot ho,e]

namespace Triple
variable (f : Triple M c)
include f

theorem empty (hs : standard M) : CL M c = [] := by
  have hn : ¬ Counted M c (c+1) := fun h => h.1 f.shape
  simp [CL,(f.only hs).1,hn]

theorem formula (hs : standard M) (ch : c ∈ children M i)
    (hi : entry M 1 i < entry M 1 c) (hz : entry M 2 c = 1)
    (vi : isOT ((valuation M).v i) = true) (vd : isOT ((valuation M).v (c+2)) = true)
    (pos : z < (valuation M).v (c+2)) (eq : (valuation M).o (c+2) = Om ((valuation M).v (c+2))) :
    (valuation M).v c = add ((valuation M).v i) (Om ((valuation M).v (c+2))) := by
  have he : blocks M (valuation M) c = [[Om ((valuation M).v (c+2))]] := by
    simp [blocks,(f.only hs).1,(f.only hs).2,f.shape,eq]
  have good : Pieces (blocks M (valuation M) c) := by
    rw [he]
    intro r hr e hm
    rw [List.mem_singleton.mp hr] at hm
    rw [List.mem_singleton.mp hm]
    exact ⟨isOT_psi_zz vd,_,_,rfl⟩
  rw [subscript (consistent hs.1 hs.2) (mem_children ch).2 (by omega) (by omega)
    (par1_of_child (mem_children_iff.mp ch).2 hi) vi good,he,weight_om vd pos]


theorem value (hs : standard M) (hg : Good3 M (valuation M)) (ch : c ∈ children M i)
    (hi : entry M 1 i < entry M 1 c) (hz : entry M 2 c = 1) :
    (valuation M).v i < (valuation M).v (c+2) ∧
    (valuation M).v c = add ((valuation M).v i) (Om ((valuation M).v (c+2))) := by
  have cons := consistent hs.1 hs.2
  have := f.mid
  have high := v_par1_lt cons hg (Classical.choose_spec (rk_std hs.1 hs.2))
    _ _ _ le_rfl f.size (by omega) (f.parent ch hi)
  refine ⟨high,f.formula hs ch hi hz (hg.ot_v _ ((mem_children ch).1.trans (mem_children ch).2))
    (hg.ot_v _ f.size) ((z_le _).trans_lt high) ?_⟩
  rw [o_cl_eq cons hg f.size,CL,(f.leaf hs).2];rfl

theorem ranked (hs : standard M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ch : c ∈ children M i)
    (hi : entry M 1 i < entry M 1 c) (hz : entry M 2 c = 1)
    (ri : rk true i < rk true n) (rc : rk false c < rk true i) :
    rk false (c+2) < rk true i ∧ (valuation M).v i < (valuation M).v (c+2) ∧
    (valuation M).v c = add ((valuation M).v i) (Om ((valuation M).v (c+2))) := by
  have hl := (mem_children ch).2
  have il := (mem_children ch).1.trans hl
  have ro := ((h.rank _ hl).2.2 (by omega)).2.2 (by omega) _ f.bumpChild f.shape _ f.grand
  have rd := (h.rank _ f.size).1.trans (ro.trans rc)
  have hp := f.parent ch hi
  have high := strict_guard h (le1_par1_up (le1_self il) hp f.size)
    (par_lt _ _ _ _ hp).ne' (rd.trans ri)
  refine ⟨rd,high,f.formula hs ch hi hz (h.sub _ il ((h.rank _ il).1.trans ri))
    (h.sub _ f.size (rd.trans ri)) ((z_le _).trans_lt high) ?_⟩
  rw [(output h hh f.size (ro.trans (rc.trans ri))).1,CL,(f.leaf hs).2];rfl

end Triple
#print axioms Triple.ranked


#print axioms Triple.formula
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

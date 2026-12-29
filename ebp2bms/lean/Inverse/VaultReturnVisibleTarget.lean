import Inverse.VaultReturnVisibleBound

/-! # Locate the first mismatch in the earlier visit by its last tall summand -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U w : T} {P D : List T} {A : List Nat}
theorem FirstZero.target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (tall : U < lev w)
    (eq : CL (M.take u) i = A ++ [c]) (len : A.length ≤ P.length) :
    A.length = P.length ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  obtain ⟨R,er⟩ := short_cl H.std hv (by omega : u ≤ b) hl.le i
  rw [eq,List.append_assoc,List.singleton_append] at er
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at total
  have same : A.length = P.length := by
    by_contra h
    have late := congrArg (List.drop (A.length+1)) total
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    have mem : w ∈ R.map (valuation (M.take b)).o := by rw [late];simp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have ck := (sib_order (cl_sorted _ _) er).2 k hk
    have col : k ∈ CL (M.take b) i := by simp [er,hk]
    have st := Sibling.take (i:=b) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall.not_ge ((f.later H hv ht hz mid branch l hl (le.trans_lt lt) col ck).trans le)
  exact ⟨same,(prefix_slot total (by simp [same])).2.symm.trans
    (f.only H.std hv hz mid branch l hl (le.trans_lt lt))⟩


#print axioms FirstZero.target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

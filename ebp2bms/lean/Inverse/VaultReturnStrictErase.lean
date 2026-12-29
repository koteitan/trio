import Inverse.VaultReturnPeer

/-! # Strict growth at a counted child

A changed old last child either keeps its subscript or had argument
zero. In either case its old term cannot rewrite past the new step.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem strict_last (H : Data M p) (hg : Good3 M (valuation M)) {A : List Nat}
    (he : CL (M.take p) x = A ++ [c])
    (lt : (valuation (M.take p)).o c < (valuation M).o c) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have hm : c ∈ CL (M.take p) x := by simp [he]
  have hsize := (mem_children (cl_mem_children hm)).2
  have hxp := (mem_children (cl_mem_children hm)).1.trans hsize
  have hc := hsize
  rw [lenT H.len] at hc
  have hl := H.len
  have hx := (mem_children (cl_mem_children hm)).1
  have hs := Sibling.take (i:=p) H.std
  have cons := consistent H.std.1 H.std.2
  have old := consistent hs.1 hs.2
  obtain ⟨R,er,eq,ev⟩ := extend_step H he
  obtain ⟨_,w,b,ew⟩ := single_o cons hg (by omega : c < M.length)
  rw [o_cl_eq old H.pre hxp,o_cl_eq cons hg (by omega : x < M.length),ev]
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨rfl,?_⟩
  apply Divergence.compare (cl_vals cons hg (by omega : x < M.length)) (cl_vals old H.pre hxp)
  refine ⟨A.map (valuation M).o,R.map (valuation M).o,[(valuation (M.take p)).o c],w,b,
    by rw [er,List.map_append,List.map_cons,ew],
    by rw [he,List.map_append,List.map_singleton,eq],?_⟩
  intro a z' hm'
  have e := List.mem_singleton.mp hm'
  refine ⟨e.trans_lt (lt.trans_eq ew),?_⟩
  intro hy _ ha
  rcases bare H hc e.symm ew with h|h
  · subst z';exact ((z_le _).not_gt hy).elim
  exact (ha.ne h).elim

theorem strict_append (H : Data M p) (hg : Good3 M (valuation M))
    (hx : x < p) (hcl : CL M x = CL (M.take p) x ++ [p]) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have mono := (Truncation.erase H.std H.len hg H.pre.ot_o).2
  have hl := H.len
  have hm : p ∈ CL M x := by simp [hcl]
  have hs := Sibling.take (i:=p) H.std
  have cons := consistent H.std.1 H.std.2
  have old := consistent hs.1 hs.2
  have hxp : x < (M.take p).length := by rw [lenT hl];omega
  by_contra rev
  apply rev
  have eq : (CL (M.take p) x).map (valuation M).o =
      (CL (M.take p) x).map (valuation (M.take p)).o := by
    rcases nil_or_snoc (CL (M.take p) x) with e|⟨A,c,e⟩
    · simp only [e,List.map_nil]
    have hc : c ∈ CL (M.take p) x := by simp [e]
    have hcp := (mem_children (cl_mem_children hc)).2
    rw [lenT hl] at hcp
    rcases lt_or_eq_of_le (mono c hcp).1 with lt|ec
    · exact (rev (strict_last H hg e lt)).elim
    rw [e,List.map_append,List.map_append,List.map_singleton,List.map_singleton,ec,
      (extend_step H e).choose_spec.2.1]
  obtain ⟨_,w,b,ew⟩ := single_o cons hg (by omega : p < M.length)
  rw [o_cl_eq old H.pre hxp,o_cl_eq cons hg (by omega : x < M.length)]
  apply psi_lt_psi_z_iff.mpr
  rcases lt_or_eq_of_le (mono x hx).2 with lt|ev
  · exact .inl lt
  refine .inr ⟨ev,?_⟩
  rw [ev]
  apply Divergence.compare (cl_vals cons hg (by omega : x < M.length)) (cl_vals old H.pre hxp)
  refine ⟨(CL (M.take p) x).map (valuation M).o,[],[],w,b,
    by rw [hcl,List.map_append,List.map_singleton,ew],
    by rw [eq,List.append_nil],?_⟩
  intro _ _ he
  contradiction

#print axioms strict_last
#print axioms strict_append
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

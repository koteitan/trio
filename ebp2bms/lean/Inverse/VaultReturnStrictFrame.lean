import Inverse.VaultReturnNewDeep

/-! # Strict growth at the last counted child using just the two Good3 valuations -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem strict_more {R : List Nat} (H : Data M p) (hg : Good3 M (valuation M))
    (hx : x < p) (hcl : CL M x = CL (M.take p) x ++ k::R) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have mono := (Truncation.erase H.std H.len hg H.pre.ot_o).2
  have hl := H.len
  have hm : k ∈ CL M x := by simp [hcl]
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
  obtain ⟨_,w,b,ew⟩ := single_o cons hg (mem_children (cl_mem_children hm)).2
  rw [o_cl_eq old H.pre hxp,o_cl_eq cons hg (by omega : x < M.length)]
  apply psi_lt_psi_z_iff.mpr
  rcases lt_or_eq_of_le (mono x hx).2 with lt|ev
  · exact .inl lt
  refine .inr ⟨ev,?_⟩
  rw [ev]
  apply Divergence.compare (cl_vals cons hg (by omega : x < M.length)) (cl_vals old H.pre hxp)
  refine ⟨(CL (M.take p) x).map (valuation M).o,R.map (valuation M).o,[],w,b,
    by rw [hcl,List.map_append,List.map_cons,ew],
    by rw [eq,List.append_nil],?_⟩
  intro _ _ he
  contradiction


theorem strict_frame (H : Data M p) (hg : Good3 M (valuation M)) (hx : x < p)
    (hc : c ∈ CL M x) (last : ∀ d ∈ CL M x, d ≤ c)
    (strict : c < p → (valuation (M.take p)).o c < (valuation M).o c) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have I := H.inv
  obtain ⟨R,eq⟩ := cl_prefix H.len I.r0p I.z2 I.sibDec I.z1c I.uat hx
  cases R with
  | cons k R => exact strict_more H hg hx eq
  | nil =>
    rw [List.append_nil] at eq
    have hA := split_last_max _ _ (cl_sorted M x) hc last
    rw [eq] at hc hA
    have hl := (mem_children (cl_mem_children hc)).2
    rw [lenT H.len] at hl
    exact strict_last H hg hA (strict hl)


#print axioms strict_frame
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

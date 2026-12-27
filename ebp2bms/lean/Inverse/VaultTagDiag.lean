import Inverse.VaultTagLift

/-! # The diagonal 210 after an arbitrary placed list of 211 groups -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

namespace Diagonal
def matrix (L : Segment) := stem L ++ [(2,1,0)]
def term (L : Segment) := wrap L (Om one)
def seq (L : Segment) := gam z (psi (unit L) (Om one) z)

theorem valid (h : Placed 0 L) : isOT (term L) = true := by
  have hd : Continuity.Seed 0 (unit L) := h.arg_small.1.outer h.arg_small.2
  have ht : isOT (psi (unit L) (Om one) z) = true := by
    refine isOT_psi_iff.mpr ⟨hd.single.1,rfl,rfl,z_le _,?_⟩
    simp [Om,comps,show lt one (unit L) = true from hd.pos]
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  have hb : Om (unit L) < psi (unit L) (Om one) z :=
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,by decide⟩)
  have hh : ∀ q ∈ comps z (Om (unit L)), q < Om (unit L) := comps_lt hd.outer
  simp [Om,one,comps] at hq hh
  rcases hq with ⟨h₀,rfl|h₁|h₁⟩
  · exact (psi_lt_psi_z_iff.mpr (.inl hd.pos) : Om one < Om (unit L)).trans hb
  · have : q = z := by tauto
    subst q; exact z_lt_psi _ _ _
  exact (hh q h₀ (.inr h₁)).trans hb

theorem advance (h : Placed 0 L) (n : Nat) : seq L (n+1) = wrap L (seq L n) := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (h.arg_small.1.outer h.arg_small.2).pos
  rw [seq,gam,fs,if_neg (by decide : Om one ≠ z),if_neg (by decide : ¬isSucc (Om one) = true),
    show cof (Om one) = .big z from rfl]
  simp only [show lt z (unit L) = true from hp,if_true]
  rfl

theorem limit (h : Placed 0 L) (n : Nat) :
    cof (term L) = .omega ∧ fs (term L) (natT n) = seq L (n+1) := by
  have hp : z < unit L := (z_lt_psi _ _ _).trans (h.arg_small.1.outer h.arg_small.2).pos
  have hn : psi (unit L) (Om one) z ≠ z := by simp
  have hc : cof (psi (unit L) (Om one) z) = .big z :=
    cof_psi_pass (by decide) (by decide) hp
  refine ⟨?_,fs_psi_diag hn hc (lt_irrefl' _) n⟩
  rw [term,wrap,cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl

theorem link (h : Placed 0 L) (hs : standard (matrix L)) :
    par (matrix L) 1 (stem L).length = some 0 ∧ evaluate (matrix L) = term L := by
  have hc := consistent hs.1 hs.2
  have ch : Child [(2,1,0)] 1 := ⟨by decide,rfl,by intro i hi hi';simp at hi';omega⟩
  have f : Frame L (matrix L) (valuation (matrix L)) 1 := frame h ch hc
  have hl : endAt L + 1 = (matrix L).length := by rw [matrix,List.length_append];rfl
  have hh : par (matrix L) 1 (endAt L) = some 0 := by
    have hx : par (matrix L) 0 1 = some 0 := by
      rw [par0_spec,e0_of_col f.root,e0_of_col f.tag]
      exact ⟨by decide,by decide,by intros;omega⟩
    have he : endAt L + 1 = (endAt L - 1) + 1 + 1 := by
      have := par_lt _ _ _ _ f.parent;omega
    rw [par,f.parent,he,climb,if_neg (by rw [e1_of_col f.tag,e1_of_col f.extra];decide),
      hx,climb,if_pos (by rw [e1_of_col f.root,e1_of_col f.extra];decide)]
  refine ⟨hh,f.eval h hs hc (x:=Om one) ?_ (valid h)⟩
  have hz : (valuation (matrix L)).v 0 = z := by
    rw [(hc _ (List.length_pos_iff.mpr f.atom.1)).2,vRhs,e1_of_col f.root,if_pos rfl]
  rw [(hc _ f.size).1,oRhs,(hc _ f.size).2,vRhs,e1_of_col f.extra,e2_of_col f.extra,
    if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl,upg,if_pos (.inr (.inr hl)),hh,
    vOpt,hz,children_last_nil hl]
  rfl

#print axioms link
#print axioms limit
end Diagonal
end Tags
end Ytosk.Inverse.Vault

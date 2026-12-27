import Inverse.IndexBlock

/-! # The intermediate value when the next anchor has no body yet -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {x y : T}

structure Gap (s y : T) : Prop where
  ot : isOT (psi z (psi s y z) z) = true
  pos : z < y

theorem gap (hs : isOT (F 0 s) = true) (hl : s < E0) (hx : isOT x = true) (hp : z < x)
    (hh : x < s) : Gap s (Om x) := by
  have ho : isOT s = true := isOT_sub (isOT_psi_iff.mp hs).2.1
  have hu : isOT (Om x) = true := tw_ot hx 1
  have hb : Om x < Om s := psi_lt_psi.mpr (.inl hh)
  have ht : Om s < psi s (Om x) z := psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
  have h₁ : isOT (psi s (Om x) z) = true := by
    refine isOT_psi_iff.mpr ⟨ho,hu,rfl,z_le _,?_⟩
    simp [Om,comps,show lt x s = true from hh]
  refine ⟨isOT_psi_iff.mpr ⟨rfl,h₁,rfl,z_le _,?_⟩,z_lt_psi _ _ _⟩
  intro t h
  simp only [comps,lt_z_false,Bool.false_eq_true,if_false,List.append_nil,List.mem_cons,
    List.mem_append] at h
  rcases h with rfl|h|h
  · exact hb.trans ht
  · apply lt_trans _ (hb.trans ht)
    apply tw_comps (x := x) 1 (z_lt_psi _ _ _) _ _ h
    intro g hg
    apply (comps_z_lt_of_lt_E0 hx (hh.trans hl) g hg).trans
    exact (hh.trans hl).trans ((by decide : E0 < Om one).trans_le
      (by rcases lt_or_eq_of_le (one_le_of_ne_z hp.ne') with h|h
          · exact (psi_lt_psi.mpr (.inl h)).le
          rw [h];exact le_rfl))
  exact (comps_z_lt_of_lt_E0 ho hl _ h).trans (hl.trans ((by decide : E0 < Om one).trans
    ((psi_lt_psi.mpr (.inl ((one_le_of_ne_z hp.ne').trans_lt hh))).trans ht)))

namespace Gap
variable (g : Gap s y)
include g

theorem valid (ha : isOT a = true) : isOT (psi a (psi s y z) z) = true :=
  isOT_psi_iff.mpr ⟨ha,(isOT_psi_iff.mp g.ot).2.1,rfl,z_le _,fun t ht =>
    comps_lt g.ot t (comps_mono (z_le _) ht)⟩

theorem compress (ha : isOT a = true) (hb : isOT b = true) (he : a ≤ b) (hl : b < s) :
    sf (psi a (psi b (psi s y z) z) z) = psi a (psi s y z) z := by
  have hh : psi a z z < psi b (psi s y z) z := by
    rcases he.eq_or_lt with rfl|h
    · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
    exact psi_lt_psi.mpr (.inl h)
  have hc : cut (add b one) (psi s y z) = psi s y z := by
    have hn : ¬ psi s y z < psi (add b one) z z := by
      have ht : add b one ≤ s := by
        rw [add_one_eq_succ hb];exact Ytosk.succ_le_of_lt hl
      rcases lt_or_eq_of_le ht with h|rfl
      · exact (psi_lt_psi.mpr (.inl h)).not_gt
      exact (psi_lt_psi.mpr (.inr (.inl ⟨rfl,g.pos⟩))).not_gt
    rw [cut,cut,if_neg (fun h => hn h.2)]
  rw [sf,sf_ot ha,sf_ot (g.valid hb),sf,add_z_right,sp,if_pos ⟨z_lt_psi _ _ _,hh⟩]
  simp only [hc,sub]
  rw [if_neg (by exact lt_irrefl' _),add_z_right]
  rfl


variable (u : Layer M 0 p j L ρ) (hc : Cons M ρ) (hv : ρ.v p = a)
    (ha : isOT a = true) (hd : Placed 0 L)
include u hc hv ha hd

theorem prepend (hi : p+Layers.size 0 L < M.length) 
    (hl : add a (unit L) < s) (hle : a ≤ add a (unit L))
    (ho : ρ.o (p+Layers.size 0 L) = psi (add a (unit L)) (psi s y z) z) : ρ.o p = psi a (psi s y z) z := by
  have h₁ : col M (offset p 0) ≠ bump M p := by
    rw [u.acol le_rfl,bump,e1_of_col u.root];simp
  have h₂ : col M (p+Layers.size 0 L) ≠ bump M (offset p 0) := by
    rw [u.edge hi,bump];simp
  have ht : topped M (offset p 0) = false := by rw [topped,u.last_kids,if_pos hi];simp [h₂]
  have hb := isOT_add ha (single hd).1
  have hh : cnt M ρ p (offset p 0) = psi (add a (unit L)) (psi s y z) z := by
    rw [cnt,if_neg h₁,if_neg (by simp [ht]),(hc _ (u.limit le_rfl)).1,oRhs,
      marker u hc hv ha hd,u.last_kids,if_pos hi,List.map_append,zero_prefix u.zeros,
      List.map_singleton,cnt,if_neg h₂,if_neg (fun g => noUpgrade (e2_of_col (u.edge hi)) g.1),
      ho,sumN_single (g.valid hb)]
    exact g.compress hb hb le_rfl hl
  rw [(hc _ u.root_lt).1,oRhs,hv,u.roots,show List.range 1 = [0] by rfl,
    List.map_singleton,List.map_singleton,hh,sumN_single (g.valid hb)]
  exact g.compress ha hb hle hl

end Gap

def jump (a s : T) := psi s (Om (add a one)) z

theorem terminal (u : Layer M 0 p j L ρ) (hc : Cons M ρ) (hv : ρ.v p = a)
    (ha : isOT a = true) (hd : Placed 0 L)
    (he : M.length = p+Layers.size 0 L+1) (es : add a (unit L) = s)
    (g : Gap s (Om (add a one))) : ρ.o p = psi a (jump a s) z := by
  have hi : p+Layers.size 0 L < M.length := by omega
  have hp := u.extra_one (by unfold Layers.size; omega) hi (e0_of_col (u.edge hi)) (e1_of_col (u.edge hi))
  have h₁ : col M (offset p 0) ≠ bump M p := by
    rw [u.acol le_rfl,bump,e1_of_col u.root];simp
  have h₂ : col M (p+Layers.size 0 L) ≠ bump M (offset p 0) := by
    rw [u.edge hi,bump];simp
  have ht : topped M (offset p 0) = false := by rw [topped,u.last_kids,if_pos hi];simp [h₂]
  have hn : upg M (p+Layers.size 0 L) = none := by rw [upg,if_pos (.inr (.inr he.symm))]
  have hk : children M (p+Layers.size 0 L) = [] := by
    apply children_eq_of (by simp)
    intro i
    simp only [List.not_mem_nil,iff_false]
    rintro ⟨hi,hp⟩
    have := par_lt _ _ _ _ hp;omega
  have hh : isOT (Om (add a one)) = true := tw_ot (isOT_add ha rfl) 1
  have ho : ρ.o (p+Layers.size 0 L) = Om (add a one) := by
    rw [(hc _ hi).1,oRhs,(hc _ hi).2,vRhs,e1_of_col (u.edge hi),e2_of_col (u.edge hi),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv,hn,hk,List.map_nil,sumN_nil]
    simp only [sf_ot (show isOT (add a one) = true from isOT_add ha rfl)]
    exact sf_ot hh
  have hj : isOT (psi s (Om (add a one)) z) = true := (isOT_psi_iff.mp g.ot).2.1
  rw [(hc _ u.root_lt).1,oRhs,hv,u.roots,show List.range 1 = [0] by rfl,
    List.map_singleton,List.map_singleton,cnt,if_neg h₁,if_neg (by simp [ht]),
    (hc _ (u.limit le_rfl)).1,oRhs,marker u hc hv ha hd,es,u.last_kids,if_pos hi,
    List.map_append,zero_prefix u.zeros,List.map_singleton,cnt,if_neg h₂,
    if_neg (fun h => noUpgrade (e2_of_col (u.edge hi)) h.1),ho,sumN_single hh,sf_ot hj,sumN_single hj]
  exact sf_ot (g.valid ha)

#print axioms terminal
#print axioms Gap.prepend
end Ytosk.Inverse.Index

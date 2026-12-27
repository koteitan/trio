import Inverse.Spiral

/-! # Reading add units with different exponents and a common final index -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

def result (a s : T) := psi a (Om s) z

theorem valid (ha : isOT a = true) (hs : isOT (F 0 s) = true) : isOT (result a s) = true :=
  isOT_psi_iff.mpr ⟨ha,(isOT_psi_iff.mp hs).2.1,rfl,z_le _,fun g hg =>
    comps_lt hs g (comps_mono (z_le _) hg)⟩

theorem compress (ha : isOT a = true) (hb : isOT b = true) (hs : isOT (F 0 s) = true)
    (he : a ≤ b) (hl : b < s) :
    sf (psi a (result b s) z) = result a s := by
  have hh : psi a z z < result b s := by
    rcases he.eq_or_lt with rfl|h
    · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
    exact psi_lt_psi.mpr (.inl h)
  have hc : cut (add b one) (Om s) = Om s := by
    have hn : ¬ Om s < psi (add b one) z z := by
      intro e
      have ht : add b one ≤ s := by
        rw [add_one_eq_succ hb];exact Ytosk.succ_le_of_lt hl
      rcases lt_or_eq_of_le ht with h|rfl
      · exact (psi_lt_psi.mpr (.inl h)).not_gt e
      exact lt_irrefl _ e
    rw [Om,cut,cut,if_neg (fun h => hn h.2)]
  rw [sf,sf_ot ha,sf_ot (valid hb hs),sf,add_z_right,result,sp,
      if_pos ⟨z_lt_psi _ _ _,hh⟩]
  simp only [hc,sub]
  rw [if_neg (by exact lt_irrefl' _),add_z_right];rfl

theorem noUpgrade (he : entry M 2 p = 0) : isUpg M p ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,_,hu⟩
  obtain ⟨m,_,_,hh,_⟩ := upg_spec (show upg M t = some p by simpa using hu)
  rw [e2_of_col hh] at he; omega

theorem last_add {x y : T} (u : T) : last (add u (psi x y z)) = psi x y z := by
  induction u with
  | z => rfl
  | psi a b t _ _ ih =>
    rw [add_psi_psi]
    split
    · rfl
    have h : add t (psi x y z) ≠ z := fun e => by rw [e] at ih; contradiction
    cases h' : add t (psi x y z) with
    | z => contradiction
    | psi => rw [h'] at ih;exact ih

variable (u : Layer M 0 p j L ρ) (hc : Cons M ρ) (hv : ρ.v p = a)
    (ha : isOT a = true) (hd : Placed 0 L)
include u

theorem clear (he : M.length = p+Layers.size 0 L) : isUpg M (offset p 0) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  have hh : upg M t = some (offset p 0) := by simpa using hu
  obtain ⟨m,hp,hq,_,hr⟩ := upg_spec hh
  rw [u.parentA le_rfl] at hq
  cases hq
  have := par_lt _ _ _ _ hp
  have hl := List.mem_range.mp ht
  have h : p+Third.span 0 ≤ t := by
    rcases hr with h|⟨_,h⟩ <;> unfold offset span at * <;> omega
  have := u.view.safe _ _ h (by unfold Layers.size at he; omega) hh
  unfold span offset at *; omega

include hc hv ha hd

theorem marker : ρ.v (offset p 0) = add a (unit L) := by
  rw [(hc _ (u.limit le_rfl)).2,vRhs,e1_of_col (u.acol le_rfl),e2_of_col (u.acol le_rfl),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,u.parentA le_rfl,vOpt,hv,u.last_kids,
    List.map_append]
  have hh : (starts (p+Third.span 0) L).map (bumpTerm M ρ (offset p 0)) =
      (L.map Prod.snd).map omega := by
    rw [← u.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (u.bump hi)]; rfl
  rw [hh,← List.cons_append]
  have he : sumN ((one :: (L.map Prod.snd).map omega) ++
      (if p+Layers.size 0 L < M.length then [p+Layers.size 0 L] else []).map
        (bumpTerm M ρ (offset p 0))) = arg L := by
    split
    · rename_i hl
      have hn : col M (p+Layers.size 0 L) ≠ Ytosk.bump M (offset p 0) := by
        rw [u.edge hl,Ytosk.bump]; simp
      rw [List.map_singleton,bumpTerm,if_neg hn,sumN_snoc,add_z_right]
      exact sf_ot hd.arg_small.1.ot
    rw [List.map_nil,List.append_nil]; rfl
  rw [he]
  exact sf_ot (isOT_add ha (single hd).1)

theorem edge_value (hl : p+Layers.size 0 L+1 < M.length)
    (he : ∃ z', col M (p+Layers.size 0 L+1) = (1+(j+1)*2,j+2,z')) :
    ρ.v (p+Layers.size 0 L) = add a (unit L) := by
  have hi : p+Layers.size 0 L < M.length := by omega
  have hp := u.extra_one (by unfold Layers.size; omega) hi (e0_of_col (u.edge hi)) (e1_of_col (u.edge hi))
  have hq := (u.parent_last (by unfold Layers.size; omega) hi).mpr (e0_of_col (u.edge hi))
  have hg : upg M (p+Layers.size 0 L) = some (offset p 0) := by
    obtain ⟨z',he⟩ := he
    rw [upg,e1_of_col (u.edge hi),e2_of_col (u.edge hi),if_neg (by omega),hp]
    simp only [e0_of_col u.root,e2_of_col u.root]
    rw [if_neg (by simp [he]),hq,climb]
    simp [u.parentA le_rfl,u.acol le_rfl,e0_of_col (u.acol le_rfl),e0_of_col he,
      Nat.add_comm 1 (j*2)]
    omega
  have ht : last (add a (unit L)) = unit L := by
    obtain ⟨x,y,e⟩ := (single hd).2
    rw [e,last_add]
  rw [(hc _ hi).2,vRhs,e1_of_col (u.edge hi),e2_of_col (u.edge hi),
    if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv,hg]
  simp only [marker u hc hv ha hd,ht,sf_ot (isOT_add ha (single hd).1)]

theorem finish (he : M.length = p+Layers.size 0 L)
    (hs : isOT (F 0 (add a (unit L))) = true) :
    ρ.o p = result a (add a (unit L)) := by
  have h₁ : col M (offset p 0) ≠ bump M p := by
    rw [u.acol le_rfl,bump,e1_of_col u.root];simp
  have ho : ρ.o (offset p 0) = Om (add a (unit L)) := by
    rw [(hc _ (u.limit le_rfl)).1,oRhs,marker u hc hv ha hd,u.tail_arg (by omega)]
    exact sf_ot (isOT_psi_iff.mp hs).2.1
  rw [(hc _ u.root_lt).1,oRhs,hv,u.roots,show List.range 1 = [0] by rfl,
    List.map_singleton,List.map_singleton,cnt,if_neg h₁,if_neg (fun h => clear u he h.1),
    ho,sumN_single (show isOT (Om (add a (unit L))) = true from (isOT_psi_iff.mp hs).2.1)]
  exact sf_ot (valid ha hs)

theorem prepend (hi : p+Layers.size 0 L < M.length) (hs : isOT (F 0 s) = true)
    (hl : add a (unit L) < s) (hle : a ≤ add a (unit L))
    (ho : ρ.o (p+Layers.size 0 L) = result (add a (unit L)) s) : ρ.o p = result a s := by
  have h₁ : col M (offset p 0) ≠ bump M p := by
    rw [u.acol le_rfl,bump,e1_of_col u.root];simp
  have h₂ : col M (p+Layers.size 0 L) ≠ bump M (offset p 0) := by
    rw [u.edge hi,bump];simp
  have ht : topped M (offset p 0) = false := by rw [topped,u.last_kids,if_pos hi];simp [h₂]
  have hb := isOT_add ha (single hd).1
  have hh : cnt M ρ p (offset p 0) = result (add a (unit L)) s := by
    rw [cnt,if_neg h₁,if_neg (by simp [ht]),(hc _ (u.limit le_rfl)).1,oRhs,
      marker u hc hv ha hd,u.last_kids,if_pos hi,List.map_append,zero_prefix u.zeros,
      List.map_singleton,cnt,if_neg h₂,if_neg (fun g => noUpgrade (e2_of_col (u.edge hi)) g.1),
      ho,sumN_single (valid hb hs)]
    exact compress hb hb hs le_rfl hl
  rw [(hc _ u.root_lt).1,oRhs,hv,u.roots,show List.range 1 = [0] by rfl,
    List.map_singleton,List.map_singleton,hh,sumN_single (valid hb hs)]
  exact compress ha hb hs hle hl

#print axioms prepend
end Ytosk.Inverse.Index

import Inverse.IndexRise

/-! # A last add unit followed by a nonempty row of plain columns -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {x y : T}

theorem tower_rise (h : x < y) (n : Nat) : tower s x n < tower s y n := by
  induction n with
  | zero => exact h
  | succ n ih => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih⟩))

theorem tower_move (s y : T) (n : Nat) :
    tower s (psi s y z) n = psi s (tower s y n) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,ih];rfl

theorem Gap.next (g : Gap s y) (h : y < psi s y z) : Gap s (psi s y z) := by
  have hs := isOT_sub (isOT_psi_iff.mp g.ot).2.1
  have hh := g.valid hs
  have hl : psi s y z < psi s (psi s y z) z := psi_lt_psi.mpr (.inr (.inl ⟨rfl,h⟩))
  refine ⟨isOT_psi_iff.mpr ⟨rfl,hh,rfl,z_le _,?_⟩,z_lt_psi _ _ _⟩
  intro t ht
  rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hl
  apply lt_trans _ hl
  apply comps_lt g.ot
  rcases List.mem_append.mp ht with ht|ht
  · exact ht
  rw [comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ ht)

theorem Gap.iterate (g : Gap s y) (h : y < psi s y z) (n : Nat) : Gap s (tower s y n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    apply ih.next
    rw [← tower_move]
    exact tower_rise h n

theorem greater (hi : i < (rail d j n).length) : d ≤ entry (rail d j n) 0 i := by
  rw [e0_of_col (rail_col (by simpa using hi))];omega


theorem layer_rail (he : M = (P ++ block j L) ++ N) (he' : N = rail ((j+1)*2) (j+1) (n+1))
    (ht : Sound L) (hc : Cons M ρ) : Layer M 0 P.length j L ρ := by
  have hl : M.length = P.length + Layers.size 0 L + N.length := by simp [he,block_len,Nat.add_assoc]
  have hg : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hh (t : Nat) : col M (P.length + Layers.size 0 L + t) = col N t := by
    rw [he,← hg,Blocks.col_right]
  have hed (hi : P.length + Layers.size 0 L < M.length) :
      col M (P.length + Layers.size 0 L) = (2+j*2,j+1,0) := by
    rw [show col M (P.length + Layers.size 0 L) = col N 0 from hh 0]
    rw [he',rail_head,show 2+j*2 = (j+1)*2 by omega];rfl
  refine ⟨by omega,?_,?_,?_,hed,?_⟩
  · rw [he,List.append_assoc];exact Blocks.col_right _ _ 0
  · intro q hp hq
    have : q = 1 := by unfold span at hq;omega
    rw [this,he,List.append_assoc,Blocks.col_right];rfl
  · have he' : (P ++ headPair j).length = P.length + span 0 := by rw [List.length_append];rfl
    rw [← he']
    apply band_view _ _ _ ht hc
    · rw [show (P ++ headPair j).length + (pieces L).length = (P ++ block j L).length by
        rw [hg,he',Layers.size,Nat.add_assoc],he,List.take_left,block,List.append_assoc]
    · rw [he',Nat.add_assoc];exact Nat.le.intro hl.symm
    · rw [he',Nat.add_assoc];exact fun hi => e0_of_col (hed hi)
  intro t hlo hhi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
  rw [he,← hg,Blocks.ent_right,he',e0_of_col (rail_col (by rw [he',rail_len] at hl;omega))]
  omega

theorem rail_sub (u : Layer M 0 p j L ρ) (hc : Cons M ρ) (hv : ρ.v p = a)
    (ha : isOT a = true) (hd : Placed 0 L)
    (h : Rail M (p+Layers.size 0 L) ((j+1)*2) j n) (hi : i < n) :
    ρ.v (p+Layers.size 0 L+i) = add a (unit L) := by
  have hl : p+Layers.size 0 L < M.length := by have := h.len;omega
  have hp := u.extra_one (by unfold Layers.size; omega) hl (e0_of_col (u.edge hl)) (e1_of_col (u.edge hl))
  have hq := (u.parent_last (by unfold Layers.size; omega) hl).mpr (e0_of_col (u.edge hl))
  have he := h.atCol (i+1) hi
  rw [← Nat.add_assoc] at he
  have hg : upg M (p+Layers.size 0 L+i) = some (offset p 0) := by
    rw [upg,e1_of_col (h.atCol i hi.le),e2_of_col (h.atCol i hi.le),if_neg (by have := h.len;omega),
      h.first hp hi.le]
    simp only [e0_of_col u.root,e2_of_col u.root]
    rw [if_neg (by simp [he]),h.skip _ hi.le,hq,climb]
    · simp [u.parentA le_rfl,u.acol le_rfl,e0_of_col (u.acol le_rfl),e0_of_col he,Nat.add_comm 1 (j*2)]
      omega
    intro t ht
    simp [h.atCol _ ht.le]
  have ht : last (add a (unit L)) = unit L := by
    obtain ⟨x,y,e⟩ := (single hd).2
    rw [e,last_add]
  rw [(hc _ (by have := h.len;omega : p+Layers.size 0 L+i < M.length)).2,vRhs,
    e1_of_col (h.atCol i hi.le),e2_of_col (h.atCol i hi.le),
    if_neg (Nat.succ_ne_zero _),if_pos rfl,h.first hp hi.le,vOpt,hv,hg]
  simp only [marker u hc hv ha hd,ht,sf_ot (isOT_add ha (single hd).1)]

theorem end_rail (u : Layer M 0 p j L ρ) (hc : Cons M ρ) (hv : ρ.v p = a)
    (ha : isOT a = true) (hd : Placed 0 L)
    (h : Rail M (p+Layers.size 0 L) ((j+1)*2) j n) (es : add a (unit L) = s)
    (he : M.length = p+Layers.size 0 L+n+1)
    (g : Gap s (tower s (Om (add a one)) n)) :
    ρ.o p = psi a (psi s (tower s (Om (add a one)) n) z) z := by
  have hi : p+Layers.size 0 L < M.length := by omega
  have hp := u.extra_one (by unfold Layers.size; omega) hi (e0_of_col (u.edge hi)) (e1_of_col (u.edge hi))
  have h₁ : col M (offset p 0) ≠ bump M p := by
    rw [u.acol le_rfl,bump,e1_of_col u.root];simp
  have h₂ : col M (p+Layers.size 0 L) ≠ bump M (offset p 0) := by
    rw [u.edge hi,bump];simp
  have ht : topped M (offset p 0) = false := by rw [topped,u.last_kids,if_pos hi];simp [h₂]
  have hn : upg M (p+Layers.size 0 L+n) = none := by rw [upg,if_pos (.inr (.inr he.symm))]
  have hh : isOT (Om (add a one)) = true := tw_ot (isOT_add ha rfl) 1
  have ho : ρ.o (p+Layers.size 0 L+n) = Om (add a one) := by
    rw [(hc _ h.len).1,oRhs,(hc _ h.len).2,vRhs,e1_of_col (h.atCol n le_rfl),e2_of_col (h.atCol n le_rfl),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,h.first hp le_rfl,vOpt,hv,hn,h.leaf,List.map_nil,sumN_nil]
    simp only [sf_ot (show isOT (add a one) = true from isOT_add ha rfl)]
    exact sf_ot hh
  have hj := (isOT_psi_iff.mp g.ot).2.1
  have hb := (isOT_psi_iff.mp hj).2.1
  have hx := h.value hc (fun i hi => (rail_sub u hc hv ha hd h hi).trans es) ho hb
  rw [(hc _ u.root_lt).1,oRhs,hv,u.roots,show List.range 1 = [0] by rfl,
    List.map_singleton,List.map_singleton,cnt,if_neg h₁,if_neg (by simp [ht]),
    (hc _ (u.limit le_rfl)).1,oRhs,marker u hc hv ha hd,es,u.last_kids,if_pos hi,
    List.map_append,zero_prefix u.zeros,List.map_singleton,cnt,if_neg h₂,
    if_neg (fun h => noUpgrade (e2_of_col (u.edge hi)) h.1),hx,sumN_single hb,sf_ot hj,sumN_single hj]
  exact sf_ot (g.valid ha)

#print axioms end_rail
end Ytosk.Inverse.Index

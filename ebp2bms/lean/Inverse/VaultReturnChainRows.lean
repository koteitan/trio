import Inverse.VaultReturnChainCalls

/-! # Rows of children after iterated returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Chain
theorem cl_length (g : Chain M d j t) (hst : s < t) :
    (CL (M.take (j+t)) (j+s)).length = (CL (M.take (d+t)) (d+s)).length := by
  have := g.before
  have eq := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at eq
  rw [eq,List.length_map]

theorem fresh_lists (hs : standard M) (hv : Prior M) (g : Chain M d j t) (hst : s < t)
    (ha : d+t ∈ CL (M.take (d+t+1)) (d+s)) (hu : j+t ∈ children M (j+s))
    (hf : Fresh M d j t s) :
    ∃ P R : List T, Divergence.kids (M.take (d+t+1)) (d+s) = P ++ [(valuation (M.take (d+t+1))).o (d+t)] ∧
      Divergence.kids M (j+s) = P ++ R ∧ ∀ e ∈ R, ∃ k ∈ CL M (j+s), j+t ≤ k ∧ e = (valuation M).o k := by
  obtain ⟨P,L,R,hP,hL,hR,_⟩ := hf
  have hm := cl_mem_children ha
  rw [children_take,List.mem_filter] at hm
  have hsn := cl_snoc hs hv hm.1 ha
  have he := g.cl_length hst
  have el := congrArg (List.drop P.length) hL
  unfold Divergence.kids at el
  rw [hsn,List.map_append,List.map_singleton,List.drop_left,
    show P.length = ((CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o).length by
      rw [List.length_map,hP,he],List.drop_left] at el
  subst L
  refine ⟨P,R,hL,hR,?_⟩
  obtain ⟨K,hK,hk⟩ := cl_tail hs hv hu
  have er := congrArg (List.drop P.length) hR
  unfold Divergence.kids at er
  rw [hK,List.map_append,List.drop_left,
    show P.length = ((CL (M.take (j+t)) (j+s)).map (valuation M).o).length by
      rw [List.length_map,hP],List.drop_left] at er
  subst R
  intro e he
  obtain ⟨k,hm,rfl⟩ := List.mem_map.mp he
  exact ⟨k,by rw [hK];exact List.mem_append_right _ hm,hk k hm,rfl⟩

theorem old_index (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hn : CL (M.take (j+t)) (shk d (j-d) c) ≠ []) :
    (valuation M).v (shk d (j-d) c) = (valuation (M.take (d+t+1))).v c := by
  have := g.size
  have := g.before
  obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  have hne := hn
  have hne' : CL (M.take (d+t)) c ≠ [] := by
    rw [g.cl (by omega : d ≤ c) (by omega)] at hne
    simpa using hne
  have hp : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv b (by omega)
  have ht := index_fixed (Sibling.take hs) hp (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length)
    (c:=c) (by rwa [List.take_take,min_eq_left (by omega)])
  rw [List.take_take,min_eq_left (by omega)] at ht
  rw [ht,index_fixed hs hv g.size.le hne]
  have eq := (g.sync t le_rfl (c-d) (by omega)).2
  rw [show d+(c-d) = c by omega,show j+(c-d) = shk d (j-d) c by rw [shk,if_pos (by omega)];omega] at eq
  exact eq.symm


theorem closed_index (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hu : j+t ∈ children M (j+s)) (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hn : CL M (shk d (j-d) c) ≠ []) :
    (valuation M).v (shk d (j-d) c) = (valuation (M.take (d+t+1))).v c := by
  have := g.size
  have := g.before
  obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  have hm := cl_mem_children hc
  rw [children_take,List.mem_filter] at hm
  have hrc := g.inserted (by omega : d ≤ d+s) hm.1 (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hrc
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
  have hne := List.ne_nil_of_mem (closed_children hu hrc.1 hrc.2 hk)
  have hne' : CL (M.take (d+t)) c ≠ [] := by
    rw [g.cl (by omega : d ≤ c) (by omega)] at hne
    simpa using hne
  have hp : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv b (by omega)
  have ht := index_fixed (Sibling.take hs) hp (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length)
    (c:=c) (by rwa [List.take_take,min_eq_left (by omega)])
  rw [List.take_take,min_eq_left (by omega)] at ht
  rw [ht,index_fixed hs hv g.size.le hne]
  have eq := (g.sync t le_rfl (c-d) (by omega)).2
  rw [show d+(c-d) = c by omega,show j+(c-d) = shk d (j-d) c by rw [shk,if_pos (by omega)];omega] at eq
  exact eq.symm

theorem fresh_agree (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hst : s < t) (hf : Fresh M d j t s)
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [c]) :
    (valuation M).o (shk d (j-d) c) = (valuation (M.take (d+t+1))).o c := by
  obtain ⟨P,L,R,hP,hL,hR,_⟩ := hf
  obtain ⟨_,_,left,right,_⟩ := Chain.align_kids hs hv g hst he
  rw [g.cl_length hst,he,List.length_append,List.length_singleton] at hP
  obtain ⟨B,e,hB⟩ := List.eq_nil_or_concat P |>.resolve_left
    (fun he => by rw [he,List.length_nil] at hP;omega)
  rw [List.concat_eq_append] at hB
  rw [hB,List.length_append,List.length_singleton] at hP
  unfold Divergence.kids at hL hR
  rw [left,hB,List.append_assoc,List.singleton_append] at hL
  rw [right,hB,List.append_assoc,List.singleton_append] at hR
  exact (at_place hR (by rw [List.length_map];omega)).1.trans (at_place hL (by omega)).1.symm

theorem matched_row (H : Data M p) (hv : Prior M)
    (g : Chain M d j t) (hst : s < t)
    (hn : ¬ Anc0 M (j+s) (j+t))
    (he : Divergence.kids (M.take (d+t+1)) (d+s) = Divergence.kids M (j+s)) :
    CL M (j+s) = (CL (M.take (d+t+1)) (d+s)).map (shk d (j-d)) ∧
      ∀ c ∈ CL (M.take (d+t+1)) (d+s), c < d+t ∧
        (valuation M).o (shk d (j-d) c) = (valuation (M.take (d+t+1))).o c := by
  have := g.before
  have := g.size
  have eq : CL M (j+s) = CL (M.take (j+t)) (j+s) :=
    of_not_not fun ne => hn (growing_list H.std hv (by omega) g.size ne)
  have right := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,← eq] at right
  have hp : Prior (M.take (d+t+1)) := by
    intro a ha
    rw [List.length_take] at ha
    rw [List.take_take,min_eq_left (by omega)]
    exact hv a (by omega)
  obtain ⟨L,hl⟩ := cl_extend (Sibling.take H.std) hp
    (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length) (d+s)
  rw [List.take_take,min_eq_left (by omega)] at hl
  unfold Divergence.kids at he
  have hlen := congrArg List.length he
  rw [hl,right] at hlen
  simp only [List.length_map,List.length_append] at hlen
  have hem : L = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hem,List.append_nil] at hl
  rw [right,hl,List.map_map] at he
  rw [hl]
  refine ⟨right,?_⟩
  intro c hc
  have hl := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at hl
  exact ⟨by omega,(List.map_inj_left.mp he _ hc).symm⟩

theorem weight_depth (hs : standard M) (g : Chain M d j t) (hst : s < t)
    (h : New M (j+s) (j+t)) : entry M 0 (d+s) + 1 < entry M 0 (d+t) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have := g.before
  have := g.offset hs
  obtain ⟨h₀,h₁,h₂⟩ := g.same s hst
  obtain ⟨b,hb,he,ha⟩ := new_path hs h (by omega) hl
  have hdepth := e0_of_col he
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  by_cases hne : b ≠ j+t
  · have := anc0_e0_lt ha hne
    omega
  push Not at hne
  subst b
  have := X.loc.2.2.1 _ _ hb he
  have := e1_of_col he
  have := e2_of_col he
  by_contra! hle
  have hp : d+t ∈ children M (d+s) := by
    have hs' := g.left_path hs hst (anc0_of_child hb)
    obtain ⟨a,hh,ha⟩ := child_toward hs' (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hh).2
    by_cases e : a = d+t
    · rwa [← e]
    have := anc0_e0_lt ha e
    omega
  have := X.loc.2.1 _ _ (by omega : entry M 2 (d+s) = 1) hp
  have := X.z2 (d+t)
  omega

theorem left_front (hs : standard M) (g : Chain M d j t) (hst : s < t)
    (h : New M (j+s) (j+t)) : Front M (d+s) ∧ s+2 ≤ t := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have := g.before
  have H := weight_depth hs g hst h
  obtain ⟨b,hb,he,ha⟩ := new_path hs h (by omega) hl
  have hr := (anc0_of_child hb).trans ha
  have hs' := g.left_path hs hst hr
  obtain ⟨c,hc,hca⟩ := child_toward hs' (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  have hxc := (mem_children hc).1
  have hct : c < d+t := lt_of_le_of_ne hca.le (by intro e;subst c;omega)
  have hcr := g.inserted (by omega : d ≤ d+s) hc hct
  have hshift : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  rw [hshift] at hcr
  have hcb : shk d (j-d) c ≤ b := by
    by_contra! hlt
    exact not_anc_sib hb hcr.1 hlt.ne (anc_between ha _ hlt.le hcr.2.le)
  have eh := (g.raised (by omega : d ≤ d+s) (by omega) (by omega : d ≤ c) hct)
  rw [hshift] at eh
  obtain ⟨k,hk,_⟩ := child_toward hca hct.ne (by omega)
  exact ⟨(front_of hs hc (eh.mp (before_bump hs hb he hcr.1 hcb)) hk).1,by omega⟩

theorem strict_weight (hs : standard M) (hv : Prior M) (g : Chain M d j t) (hst : s < t)
    (ha : d+t ∈ children M (d+s)) (eb : col M (d+t) = bump M (d+s))
    (hn : ¬ New M (j+s) (j+t)) (hpieces : Pieces (blocks M (valuation M) (j+s)))
    (ih : ∀ c ∈ children M (j+s), col M c = bump M (j+s) → ∀ k ∈ children M c,
      ∀ a, d+s < a → a < d+t → k = a+(j-d) →
      (valuation M).o k ≤ (valuation (M.take (d+t+1))).o a) :
    bumpW M (valuation M) (j+s) < bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
  have hdj := g.before
  have hl := g.size
  have heq : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  have hblocks := g.blocks_eq (by omega : d ≤ d+s) (by omega) (valuation M)
  rw [heq,← unchanged hn (by omega)] at hblocks
  have hp := (hv (d+t+1) (by omega)).1.1
  let ρ := pullback d (j-d) (valuation M)
  have he : bumpW M (valuation M) (j+s) = bumpW (M.take (d+t)) ρ (d+s) := by
    rw [bump_weight hpieces,hblocks]
    exact (bump_weight (by rw [← hblocks];exact hpieces)).symm
  rw [he]
  have old : (M.take (d+t+1)).take (d+t) = M.take (d+t) := by rw [List.take_take,min_eq_left (by omega)]
  have step (c) (hc : c ∈ children (M.take (d+t+1)) (d+s)) (hc' : c < d+t)
      (hb : col (M.take (d+t+1)) c = bump (M.take (d+t+1)) (d+s))
      (k) (hk : k ∈ children (M.take (d+t+1)) c) (hk' : k < d+t) :
      ρ.o k ≤ (valuation (M.take (d+t+1))).o k ∧ isOT (ρ.o k) = true := by
    rw [children_take,List.mem_filter] at hc hk
    have hxc := (mem_children hc.1).1
    have hck := (mem_children hk.1).1
    have hcl := (mem_children hc.1).2
    have hdc := g.inserted (by omega : d ≤ d+s) hc.1 hc'
    have hdk := g.inserted (by omega : d ≤ c) hk.1 hk'
    rw [heq] at hdc
    rw [col_take M (by omega : c < d+t+1),bump_take M (by omega : d+s < d+t+1)] at hb
    have hbc := (g.raised (by omega : d ≤ d+s) (by omega) (by omega : d ≤ c) hc').mpr hb
    rw [heq] at hbc
    exact ⟨ih _ hdc.1 hbc _ hdk.1 k (by omega) hk' (if_pos (by omega : d ≤ k)),
      (pieces_iff.mp hpieces _ hdc.1 hbc _ hdk.1).1⟩

  let σ := valuation (M.take (d+t+1))
  have ho : ∀ j ∈ children (M.take (d+t)) (d+s), col (M.take (d+t)) j = bump (M.take (d+t)) (d+s) →
      ∀ k ∈ children (M.take (d+t)) j, isOT (σ.o k) = true := by
    intro _ _ _ k hk
    have hl := (mem_children hk).2
    rw [List.length_take] at hl
    exact hp.ot_o k (by rw [List.length_take];omega)
  have comp : bumpW (M.take (d+t)) ρ (d+s) ≤ bumpW (M.take (d+t)) σ (d+s) := by
    have aux (c) (hc : c ∈ children (M.take (d+t)) (d+s)) (hc' : c < d+t)
        (hb : col (M.take (d+t)) c = bump (M.take (d+t)) (d+s))
        (k) (hk : k ∈ children (M.take (d+t)) c) (hk' : k < d+t) :
        ρ.o k ≤ σ.o k ∧ isOT (ρ.o k) = true := by
      rw [children_take,List.mem_filter] at hc hk
      rw [col_take M hc',bump_take M (by omega : d+s < d+t)] at hb
      apply step c _ hc' _ k _ hk'
      · rw [children_take,List.mem_filter];exact ⟨hc.1,decide_eq_true (by omega)⟩
      · rw [col_take M (by omega : c < d+t+1),bump_take M (by omega : d+s < d+t+1),hb]
      rw [children_take,List.mem_filter];exact ⟨hk.1,decide_eq_true (by omega)⟩
    have h := bumpW_prefix_le_full (N:=M.take (d+t)) (τ:=ρ)
      (σ:=σ) (by omega : d+s < d+t)
      (fun c hc l b k hk l' => (aux c hc l b k hk l').1)
      (fun c hc l b k hk l' => (aux c hc l b k hk l').2) ho
    rw [List.take_take,min_self] at h
    exact h.1
  apply comp.trans_lt
  rw [← old]
  apply extra_bump (by rw [List.length_take];omega)
  · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩
  · rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1),eb]
  apply pieces_iff.mpr
  intro _ _ _ k hk
  exact ⟨hp.ot_o _ (mem_children hk).2,o_psi_form (consistent (Sibling.take hs).1 (Sibling.take hs).2) (mem_children hk).2⟩


#print axioms fresh_lists
#print axioms strict_weight
end Chain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

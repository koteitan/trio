import Inverse.VaultReturnVisible

/-! # A visible branch on the left and a new sibling on the right

If the branch starts at an old counted child, equality at that
position is impossible. A rewrite would require a raised child
on the left and a child at least at the parent level on the right.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {ρ : Valn}

theorem Visible.ancestor (h : Visible M x c) : Anc0 M c x := by
  induction h with
  | here => exact .refl _
  | step hc _ ih => exact (anc0_of_child (cl_mem_children hc)).trans ih

theorem high_nonleaf (hs : standard M) (h : Ready M ρ rk i) (hc : c ∈ CL M i)
    (ha : Anc0 M c x) (hne : c ≠ x) (hgt : ρ.v i < ρ.v c) :
    entry M 1 i < entry M 1 c := by
  by_contra! hl
  have hm := cl_mem_children hc
  have hi := (mem_children hm).2
  have h₂ : entry M 2 c = 0 := of_not_not fun he => hl.not_gt (row_two hs hc he)
  by_cases h₁ : entry M 1 c = 0
  · rw [(h.cons c hi).2,vRhs,if_pos h₁] at hgt
    exact hgt.not_ge (z_le _)
  cases hu : upg M c with
  | some k =>
    obtain rfl := upward h hs hc hgt hu
    exact hne (leaf_of_upg_next (sInvXJ_std hs.1 hs.2).1.r0p hu x ha).symm
  | none =>
    have X := (sInvXJ_std hs.1 hs.2).1
    obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero h₁)
    have hp' := hp
    rw [par1_find,ancL_eq (mem_children_iff.mp hm).2,List.find?_cons,decide_eq_false hl.not_gt] at hp'
    have hlt := h.find i h.size (h.rank _ h.size).1 _ m hl hp'
    have hot := h.parent_ot hc
    rw [(h.cons _ hi).2,vRhs,if_neg h₁,if_pos h₂,hu] at hgt
    change ρ.v i < sf (add (vOpt ρ (par M 1 c)) one) at hgt
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hp] at hgt
    exact hgt.not_ge (succ_le_of_lt hlt)

theorem old_last (hc : c ∈ CL (M.take a) x) (hp : Visible (M.take (a+1)) a c) :
    ∃ A, CL (M.take a) x = A ++ [c] := by
  have ha := anc0_of_take hp.ancestor
  obtain ⟨A,B,he⟩ := List.append_of_mem hc
  have ho := cl_sorted (M.take a) x
  rw [he] at ho
  have hb : B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hm
    have hcb := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 b hm
    have hc' := cl_mem_children hc
    have hb' := cl_mem_children (show b ∈ CL (M.take a) x by simp [he,hm])
    rw [children_take,List.mem_filter] at hc' hb'
    have hba : b < a := of_decide_eq_true hb'.2
    exact not_anc_sib hc'.1 hb'.1 hcb.ne (anc_between ha _ hcb.le hba.le)
  exact ⟨A,by rw [he,hb]⟩

theorem fresh_agree (hs : standard M) (hv : Prior M) (g : Cut.Split M d j t)
    (hst : s < t) (hf : Fresh M d j t s)
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [c]) :
    (valuation M).o (shk d (j-d) c) = (valuation (M.take (d+t+1))).o c := by
  obtain ⟨P,L,R,hP,hL,hR,_⟩ := hf
  obtain ⟨_,_,left,right,_⟩ := Split.align_kids hs hv g hst he
  rw [g.cl_length hst,he,List.length_append,List.length_singleton] at hP
  obtain ⟨B,e,hB⟩ := List.eq_nil_or_concat P |>.resolve_left
    (fun he => by rw [he,List.length_nil] at hP;omega)
  rw [List.concat_eq_append] at hB
  rw [hB,List.length_append,List.length_singleton] at hP
  unfold Divergence.kids at hL hR
  rw [left,hB,List.append_assoc,List.singleton_append] at hL
  rw [right,hB,List.append_assoc,List.singleton_append] at hR
  exact (at_place hR (by rw [List.length_map];omega)).1.trans (at_place hL (by omega)).1.symm

theorem fresh_off (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hp : Visible (M.take (d+t+1)) (d+t) c)
    (stop : ¬ Anc0 M (shk d (j-d) c) (j+t)) : ¬ Fresh M d j t s := by
  intro hf
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨hsc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  obtain ⟨A,he⟩ := old_last hc hp
  have eq := fresh_agree H.std hv g ctx.within hf he
  obtain ⟨_,_,_,right,_⟩ := Split.align_kids H.std hv g ctx.within he
  have hm : shk d (j-d) c ∈ CL M (j+s) := by simp [right]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
  rw [show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega] at hm stop eq
  have cnt : Counted M (j+s) (j+v) := of_decide_eq_true (List.mem_filter.mp hm).2
  have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
  exact visible_ne H hv h hh (ctx.desc (by omega) hr) stop hp eq

theorem visible_raised (H : Data M p) (hv : Prior M)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hp : Visible (M.take (d+t+1)) (d+t) c)
    (hn : ¬ Fresh M d j t s) : entry M 1 (d+s) < entry M 1 c := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨hsc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  obtain ⟨A,he⟩ := old_last hc hp
  cases bad.need with
  | fresh P l r x sz hL hR => exact (hn ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩).elim
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    rw [g.cl_length ctx.within,he,List.length_append,List.length_singleton] at sz
    obtain ⟨L,_,left,_⟩ := Split.align_kids H.std hv g ctx.within he
    unfold Divergence.kids at hL
    rw [left] at hL
    have eqL := (at_place hL (by omega)).1
    have hs := Sibling.take (i:=d+t+1) H.std
    have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
    have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
    have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
        (Classical.choose (rk_std hs.1 hs.2)) (d+s) :=
      ⟨consistent hs.1 hs.2,Classical.choose_spec (rk_std hs.1 hs.2),by omega,
        fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
    obtain ⟨v,ev⟩ := o_psi_sub ready.cons hl
    rw [sf_ot (hg.ot_v _ hl),eqL] at ev
    have gt := ((bad.equal.symm.trans_le hsub).trans_lt hlt).trans_eq (psi.inj ev).1
    have high := high_nonleaf hs ready (by simp [left] : c ∈ CL (M.take (d+t+1)) (d+s))
      hp.ancestor (by omega) gt
    rwa [entry_take M 1 (by omega),entry_take M 1 (by omega)] at high

theorem visible_cross (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hp : Visible (M.take (d+t+1)) (d+t) c)
    (hu : j+t ∈ children M (j+s)) :
    entry M 1 (d+s) < entry M 1 c ∧ entry M 1 (j+s) ≤ entry M 1 (j+t) ∧
      ∃ k ∈ CL M (j+s), j+t ≤ k ∧ (valuation M).v (j+s) ≤ (valuation M).v k ∧ CL M k ≠ [] := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨hsc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  have hc' := cl_mem_children hc
  rw [children_take,List.mem_filter] at hc'
  have hr := g.inserted (by omega : d ≤ d+s) hc'.1 (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hr
  have hn := fresh_off H hv h hh ctx hc hp (not_anc_sib hr.1 hu hr.2.ne)
  have right := (direct_cases H hv h hh ctx bad hu).resolve_left hn
  refine ⟨visible_raised H hv ctx bad hc hp hn,?_,right⟩
  obtain ⟨k,hk,hle,hge,_⟩ := right
  have hm := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have small := (h.rank _ (by omega : j+s < M.length)).2.1 _ hm cnt.1 cnt.2
  by_contra! hl
  exact hge.not_gt (child_below_parent H h hh ctx.prior hm
    ((h.rank _ (mem_children hm).2).1.trans small) ctx.small ((child_mid H.std hu hm hle).trans_lt hl))

#print axioms fresh_off
#print axioms visible_cross
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

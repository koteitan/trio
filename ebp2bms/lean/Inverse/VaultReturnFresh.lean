import Inverse.VaultReturnBelow
import Ytosk.V3ASibStep

/-! # New counted children at a cut

If the difference is itself a child, any new counted child is at
or beyond the difference. Earlier children can no longer lose their
topped status.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem counted_zero (h : entry M 2 c = 0) : Counted M y c := by
  refine ⟨fun e => ?_,fun h' => ?_⟩
  · have := e2_of_col e
    omega
  have hu := h'.1
  unfold isUpg at hu
  obtain ⟨v,_,hv⟩ := List.any_eq_true.mp hu
  exact upg_ne_e2z (of_decide_eq_true hv) h

theorem cl_earlier (hu : u ∈ children M y) (hc : c ∈ CL M y) (hlt : c < u) :
    c ∈ CL (M.take u) y := by
  have hm := cl_mem_children hc
  have hcnt : Counted M y c := of_decide_eq_true (List.mem_filter.mp hc).2
  have hy := (mem_children hu).1
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨hm,decide_eq_true hlt⟩,decide_eq_true ?_⟩
  unfold Counted
  rw [col_take M hlt,bump_take M hy,ASib.topped_take_of_sib hm hu hlt le_rfl]
  refine ⟨hcnt.1,fun he => hcnt.2 ⟨?_,he.2⟩⟩
  obtain ⟨k,hk,hk'⟩ := (isUpg_take M (mem_children hu).2.le c).mp he.1
  unfold isUpg
  exact List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by have := (mem_children hu).2;omega),decide_eq_true hk'⟩

theorem cl_extend (hs : standard M) (hv : Prior M) (hu : u ≤ M.length) (y : Nat) :
    ∃ L, CL M y = CL (M.take u) y ++ L := by
  rcases nil_or_snoc (CL (M.take u) y) with he|⟨A,c,he⟩
  · exact ⟨_,by rw [he,List.nil_append]⟩
  obtain ⟨L,hL,_⟩ := extend hs hv hu he
  exact ⟨L,by rw [he,List.append_assoc,List.singleton_append,hL]⟩

theorem cl_tail (hs : standard M) (hv : Prior M) (hu : u ∈ children M y) :
    ∃ L, CL M y = CL (M.take u) y ++ L ∧ ∀ k ∈ L, u ≤ k := by
  obtain ⟨L,hL⟩ := cl_extend hs hv (mem_children hu).2.le y
  refine ⟨L,hL,?_⟩
  intro k hk
  by_contra! hlt
  have hk' : k ∈ CL M y := by rw [hL];exact List.mem_append_right _ hk
  have order := cl_sorted M y
  rw [hL] at order
  exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _ (cl_earlier hu hk' hlt) _ hk)

theorem cl_snoc (hs : standard M) (hv : Prior M) (ha : a ∈ children M x)
    (hc : a ∈ CL (M.take (a+1)) x) :
    CL (M.take (a+1)) x = CL (M.take a) x ++ [a] := by
  have hl := (mem_children ha).2
  have hp : Prior (M.take (a+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv b (by omega)
  have ha' := cl_mem_children hc
  obtain ⟨L,hL,he⟩ := cl_tail (Sibling.take hs) hp ha'
  rw [List.take_take,min_eq_left (by omega)] at hL
  have all (k) (hk : k ∈ L) : k = a := by
    have hm : k ∈ CL (M.take (a+1)) x := by rw [hL];exact List.mem_append_right _ hk
    have hl := (mem_children (cl_mem_children hm)).2
    rw [List.length_take] at hl
    have := he _ hk
    omega
  rw [hL] at hc ⊢
  cases L with
  | nil =>
    rw [List.append_nil] at hc
    have := (mem_children (cl_mem_children hc)).2
    rw [List.length_take] at this
    omega
  | cons b L =>
    obtain rfl : b = a := all _ List.mem_cons_self
    have hord := cl_sorted (M.take (b+1)) x
    rw [hL] at hord
    have hem : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 k hk).ne
        (all k (by simp [hk])).symm
    rw [hem]

theorem OutputCase.not_ordered (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s) :
    ¬ Divergence.Ordered ((valuation M).v (j+s))
      (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have hc := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  obtain ⟨he,ho⟩ := output h hh hr ctx.small
  have row : Row (kids M (j+s)) := by
    refine ⟨?_,hh _ hr ctx.small⟩
    intro x hx
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hx
    exact ho c hm
  intro ok
  apply bad.reverse.not_ge
  rw [he,o_cl_eq hc hg hl,← bad.equal]
  exact psi_le_psi_arg (ordered_le (cl_vals hc hg hl) row ok)

def Fresh (M : Mat) (d j t s : Nat) :=
  ∃ P L R : List T, P.length = (CL (M.take (j+t)) (j+s)).length ∧
    kids (M.take (d+t+1)) (d+s) = P ++ L ∧ kids M (j+s) = P ++ R ∧ R ≠ []

theorem Split.cl_length (g : Cut.Split M d j t) (hst : s < t) :
    (CL (M.take (j+t)) (j+s)).length = (CL (M.take (d+t)) (d+s)).length := by
  have := g.before
  have eq := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at eq
  rw [eq,List.length_map]

theorem fresh_lists (hs : standard M) (hv : Prior M) (g : Cut.Split M d j t) (hst : s < t)
    (ha : d+t ∈ CL (M.take (d+t+1)) (d+s)) (hu : j+t ∈ children M (j+s))
    (hf : Fresh M d j t s) :
    ∃ P R : List T, kids (M.take (d+t+1)) (d+s) = P ++ [(valuation (M.take (d+t+1))).o (d+t)] ∧
      kids M (j+s) = P ++ R ∧ ∀ e ∈ R, ∃ k ∈ CL M (j+s), j+t ≤ k ∧ e = (valuation M).o k := by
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

theorem fresh_low (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : d+t ∈ CL (M.take (d+t+1)) (d+s)) (hu : j+t ∈ children M (j+s))
    (hy : entry M 1 (j+t) < entry M 1 (j+s)) (hf : Fresh M d j t s) : False := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := g.offset H.std
  have := ctx.within
  have h₀ := (g.same s ctx.within).1
  have hm := cl_mem_children ha
  rw [children_take,List.mem_filter] at hm
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have ht := g.drop
  have := X.r0p _ _ (mem_children_iff.mp hu).2
  have := X.r0p _ _ (mem_children_iff.mp hm.1).2
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have ha' : entry M 1 (j+t) < entry M 1 (d+t) := by
    have h := (g.same s ctx.within).2.1
    by_contra! hle
    have := (sInvXJ_std H.std.1 H.std.2).2 _ _
      (by omega : entry M 2 (d+t) ≠ 0) (mem_children_iff.mp hm.1).2
    omega
  obtain ⟨P,R,hL,hR,hall⟩ := fresh_lists H.std hv g ctx.within ha hu hf
  have hs := Sibling.take (i:=d+t+1) H.std
  have hl : d+t < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨w,hw⟩ := o_psi_sub (consistent hs.1 hs.2) hl
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl)] at hw
  apply bad.not_ordered H hv h hh ctx
  right
  refine ⟨P,[],R,_,w,by rw [hL,hw],hR,?_⟩
  intro b a hb
  obtain ⟨k,hk,hle,eq⟩ := hall _ hb
  have hc := cl_mem_children hk
  have he := AQS.sib_colLe X.loc.1 hu hc hle
  rw [entry_col M k,entry_col M (j+t)] at he
  simp only [colLe] at he
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  obtain ⟨h₁,h₂⟩ := lower_child H hv h hh ctx bad hm.1 (by omega) hk (by omega) (by omega)
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := ((h.rank _ (by omega : j+s < M.length)).2.1 k hc cnt.1 cnt.2).trans ctx.small
  have hr' := (h.rank _ (mem_children hc).2).1.trans hr
  obtain ⟨v,heq⟩ := o_psi_sub h.cons (mem_children hc).2
  rw [sf_ot (h.sub _ (mem_children hc).2 hr'),← eq] at heq
  cases heq
  exact ⟨psi_lt_psi_z_iff.mpr (.inl h₂),fun _ hge => (h₁.not_ge hge).elim⟩

#print axioms fresh_lists
#print axioms fresh_low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

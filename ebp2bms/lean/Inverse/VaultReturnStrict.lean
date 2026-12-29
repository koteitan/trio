import Inverse.VaultReturnMinimum

/-! # Strict comparison along a descending middle row

The left path may be arbitrarily long. The right path can leave
the common subtree early, or acquire further siblings at the cut.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {ρ : Valn}


inductive Quiet (M : Mat) (a : Nat) : Nat → Prop
  | here : Quiet M a a
  | step {x c : Nat} (hc : c ∈ children M x) (hz : entry M 2 c = 0)
      (he : entry M 1 c ≤ entry M 1 x) (path : Quiet M a c) : Quiet M a x

theorem Quiet.ancestor (path : Quiet M a x) : Anc0 M x a := by
  induction path with
  | here => exact .refl _
  | step hc _ _ _ ih => exact (anc0_of_child hc).trans ih

theorem zero_take (hc : c ∈ children M x) (hz : entry M 2 c = 0) (hl : c < a) :
    c ∈ CL (M.take a) x := by
  apply List.mem_filter.mpr
  exact ⟨by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true hl⟩,
    decide_eq_true (counted_zero (by rwa [entry_take M 2 hl]))⟩

theorem Quiet.visible (path : Quiet M a x) : Visible (M.take (a+1)) a x := by
  induction path with
  | here => exact .here
  | step hc hz _ sub ih => exact .step (zero_take hc hz (Nat.lt_succ_of_le sub.ancestor.le)) ih

structure TieOrBad (M : Mat) (d j t s : Nat) : Prop where
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  unsplit : ¬ Divergence.Split ((valuation M).v (j+s))
    (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))
  rows : kids (M.take (d+t+1)) (d+s) = kids M (j+s) ∨
    Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
      (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))

theorem Stage.tie_or_bad (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (rev : (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o (j+s)) :
    TieOrBad M d j t s := by
  have g := ctx.window
  have hst := ctx.within
  have hr := ctx.small
  have := g.size
  have := g.before
  have hlr : j+s < M.length := by omega
  have hll : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  obtain ⟨he,ho⟩ := output h hh hlr hr
  have hleft : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals hc hg hll
  have hright : Row (kids M (j+s)) := by
    refine ⟨?_,hh _ hlr hr⟩
    intro x hx
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hx
    exact ho _ hm
  have hsub : (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) :=
    ctx.inside false s hst (h.rank _ hlr).1
  rw [he,o_cl_eq hc hg hll] at rev
  rcases lt_or_eq_of_le hsub with hlt|eq
  · exact (rev.not_gt (psi_lt_psi_z_iff.mpr (.inl hlt))).elim
  rw [← eq] at rev
  have harg : spArg ((valuation M).v (j+s)) z (sumN (kids (M.take (d+t+1)) (d+s))) ≤
      spArg ((valuation M).v (j+s)) z (sumN (kids M (j+s))) :=
    le_of_not_gt fun lt => rev.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩))
  refine ⟨eq,fun sp => harg.not_gt (Divergence.compare hleft hright sp),?_⟩
  exact (Chain.from_children H hv h g hst ctx.inside hleft hright _).imp_left
    fun ord => eq_rows hleft hright (harg.antisymm (ordered_le hleft hright ord)) ord

theorem Stage.need_path (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (need : Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
      (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))) :
    Anc0 M (j+s) (j+t) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  by_cases hne : CL M (j+s) = CL (M.take (j+t)) (j+s)
  case neg => exact growing_list H.std hv (by omega) g.size hne
  have len : (kids M (j+s)).length = (CL (M.take (j+t)) (j+s)).length := by
    rw [Divergence.kids,List.length_map,hne]
  cases need with
  | fresh P l r x sz hL hR =>
    rw [hR,List.length_append,List.length_cons] at len
    omega
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    rw [hR,List.length_append,List.length_cons] at len
    obtain rfl : r = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : psi a y z = x := List.mem_singleton.mp hm
    have hy' := (z_le _).trans_lt hy
    rw [g.cl_length ctx.within] at sz
    rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with he|⟨A,c,he⟩
    · simp [he] at sz
    have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
    obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hcl
    obtain ⟨L,R,left,right,_⟩ := Chain.align_kids H.std hv g ctx.within he
    unfold Divergence.kids at hL hR
    rw [left] at hL
    rw [right] at hR
    simp only [he,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at sz
    have eqL := (at_place hL sz).1
    have eqR := (at_place hR (by rw [List.length_map,sz])).1
    have hm : shk d (j-d) c ∈ CL M (j+s) := by simp [right]
    have cnt : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hm).2
    have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
    have hx := (output h hh (mem_children (cl_mem_children hm)).2 (hr.trans ctx.small)).1
    rw [eqR] at hx
    obtain ⟨ea,ey,_⟩ := psi.inj hx
    by_cases hem : CL (M.take (j+t)) (shk d (j-d) c) = []
    · have hne' : CL M (shk d (j-d) c) ≠ CL (M.take (j+t)) (shk d (j-d) c) := by
        intro h'
        rw [h',hem] at ey
        exact hy'.ne ey.symm
      apply (anc0_of_child (cl_mem_children hm)).trans
      apply growing_list H.std hv _ g.size hne'
      rw [shk,if_pos (by omega)];omega
    have eq := Chain.old_index H.std hv g hc hem
    have hs := Sibling.take (i:=d+t+1) H.std
    have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
    obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
    rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
    exact (hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)).elim



theorem Stage.old_trigger (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (hu : j+t ∈ children M (j+s)) {w b a y : T} {P l r : List T}
    (sz : P.length+1 = (CL (M.take (j+t)) (j+s)).length)
    (left : kids (M.take (d+t+1)) (d+s) = P ++ psi w b z::l)
    (right : kids M (j+s) = P ++ psi a y z::r)
    (hy : z < y) (hlt : a < w) : False := by
  have g := ctx.window
  have := g.size
  have := g.before
  rw [g.cl_length ctx.within] at sz
  rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with he|⟨A,c,he⟩
  · simp [he] at sz
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  obtain ⟨L,R,hL,hR,_⟩ := Chain.align_kids H.std hv g ctx.within he
  unfold Divergence.kids at left right
  rw [hL] at left
  rw [hR] at right
  simp only [he,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at sz
  have eqL := (at_place left sz).1
  have eqR := (at_place right (by rw [List.length_map,sz])).1
  have hm : shk d (j-d) c ∈ CL M (j+s) := by simp [hR]
  have cnt : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hm).2
  have hr := (h.rank _ ((mem_children hu).1.trans g.size)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
  have hx := (output h hh (mem_children (cl_mem_children hm)).2 (hr.trans ctx.small)).1
  rw [eqR] at hx
  obtain ⟨ea,ey,_⟩ := psi.inj hx
  have hn : CL M (shk d (j-d) c) ≠ [] := by
    intro hem
    rw [hem] at ey
    exact hy.ne ey.symm
  have eq := Chain.closed_index H.std hv g hu hc hn
  have hs := Sibling.take (i:=d+t+1) H.std
  have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
  exact hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)

theorem last_on_path (hc : c ∈ CL (M.take a) x) (ha : Anc0 M c a) :
    ∃ A, CL (M.take a) x = A ++ [c] := by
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

theorem TieOrBad.propagate (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true) (weak : TieOrBad M d j t s)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hp : Anc0 M c (d+t))
    (hmid : entry M 1 c ≤ entry M 1 (d+s)) :
    (valuation M).o (shk d (j-d) c) = (valuation (M.take (d+t+1))).o c := by
  obtain ⟨A,he⟩ := last_on_path hc hp
  have g := ctx.window
  rcases weak.rows with eq|need
  · obtain ⟨_,_,left,right,common,_⟩ := Chain.align_kids H.std hv g ctx.within he
    unfold Divergence.kids at eq
    rw [left,right,List.map_append,List.map_append,common,List.map_cons,List.map_cons] at eq
    exact (List.cons.inj (List.append_cancel_left eq)).1.symm
  by_cases hf : Fresh M d j t s
  · exact Chain.fresh_agree H.std hv g ctx.within hf he
  exfalso
  apply hmid.not_gt
  have := g.before
  have := g.size
  have := ctx.within
  obtain ⟨hsc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  cases need with
  | fresh P l r x sz hL hR => exact (hf ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩).elim
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    rw [g.cl_length ctx.within,he,List.length_append,List.length_singleton] at sz
    obtain ⟨L,_,left,_⟩ := Chain.align_kids H.std hv g ctx.within he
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
    have gt := ((weak.equal.symm.trans_le hsub).trans_lt hlt).trans_eq (psi.inj ev).1
    have high := high_nonleaf hs ready (by simp [left] : c ∈ CL (M.take (d+t+1)) (d+s))
      ((anc0_congr_le (B:=d+t) (fun _ h => par_take M 0 _ (by omega : _ < d+t+1)) le_rfl).mpr hp)
      (by omega) gt
    rwa [entry_take M 1 (by omega),entry_take M 1 (by omega)] at high

theorem TieOrBad.fresh (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (weak : TieOrBad M d j t s)
    (ha : d+t ∈ children M (d+s)) (hc : d+t ∈ CL (M.take (d+t+1)) (d+s))
    (hu : j+t ∈ children M (j+s)) (hy : entry M 1 (j+t) < entry M 1 (j+s)) :
    Fresh M d j t s := by
  rcases weak.rows with eq|need
  · have left := cl_snoc H.std hv ha hc
    refine ⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,
      [(valuation (M.take (d+t+1))).o (d+t)],[(valuation (M.take (d+t+1))).o (d+t)],
      by rw [List.length_map,ctx.window.cl_length ctx.within],?_,?_,List.cons_ne_nil _ _⟩
    · rw [Divergence.kids,left,List.map_append,List.map_singleton]
    rw [← eq,Divergence.kids,left,List.map_append,List.map_singleton]
  cases need with
  | fresh P l r x sz hL hR => exact ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩
  | rewrite P l r x w b a y sz hL hR _ hm hy' hsub hlt =>
    exfalso
    rcases List.mem_cons.mp hm with e|he
    · subst x
      exact (Stage.old_trigger H hv h hh ctx hu sz hL hR ((z_le _).trans_lt hy') hlt).elim
    obtain ⟨K,hK,hk⟩ := cl_tail H.std hv hu
    have er := congrArg (List.drop (P.length+1)) hR
    unfold Divergence.kids at er
    rw [show P ++ x::r = (P ++ [x]) ++ r by simp,
      show P.length+1 = (P ++ [x]).length by simp,List.drop_left,List.length_append,List.length_singleton,
      hK,List.map_append,show P.length+1 = ((CL (M.take (j+t)) (j+s)).map (valuation M).o).length by
        rw [List.length_map,sz],List.drop_left] at er
    rw [← er] at he
    obtain ⟨k,hle,e⟩ := List.mem_map.mp he
    have hc : k ∈ CL M (j+s) := by rw [hK];exact List.mem_append_right _ hle
    have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hc).2
    have hr := (h.rank _ ((mem_children hu).1.trans ctx.window.size)).2.1 _ (cl_mem_children hc) cnt.1 cnt.2
    have ho := (output h hh (mem_children (cl_mem_children hc)).2 (hr.trans ctx.small)).1
    rw [e] at ho
    obtain ⟨ea,_,_⟩ := psi.inj ho
    exact (hsub.trans_eq ea).not_gt (child_below_parent H h hh ctx.prior (cl_mem_children hc)
      ((h.rank _ (mem_children (cl_mem_children hc)).2).1.trans hr) ctx.small
      ((child_mid H.std hu (cl_mem_children hc) (hk _ hle)).trans_lt hy))

theorem TieOrBad.direct (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (weak : TieOrBad M d j t s)
    (ha : d+t ∈ children M (d+s)) (hz : entry M 2 (d+t) = 0)
    (hmid : entry M 1 (d+t) ≤ entry M 1 (d+s)) : False := by
  have hcnt := zero_take ha hz (by omega : d+t < d+t+1)
  have hr : Anc0 M (j+s) (j+t) := by
    rcases weak.rows with eq|need
    · by_contra stop
      exact (lt_irrefl _) ((Chain.matched_row H hv ctx.window ctx.within stop eq).2 _ hcnt).1
    exact Stage.need_path H hv h hh ctx need
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := g.offset H.std
  have h₀ := (g.same s ctx.within).1
  have h₁ := (g.same s ctx.within).2.1
  have ha' := (mem_children_iff.mp ha).2
  have := X.r0p _ _ ha'
  have := X.r1s _ _ ha'
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have := anc0_e0_lt hr (by omega)
  have hu : j+t ∈ children M (j+s) := by
    obtain ⟨b,hb,hb'⟩ := child_toward hr (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hb).2
    by_cases e : b = j+t
    · rwa [← e]
    have := anc0_e0_lt hb' e
    omega
  have hy : entry M 1 (j+t) < entry M 1 (j+s) := by omega
  have ha'lt : entry M 1 (j+t) < entry M 1 (d+t) := by omega
  have hf := weak.fresh H hv h hh ctx ha hcnt hu hy
  obtain ⟨P,R,hL,hR,hall⟩ := Chain.fresh_lists H.std hv g ctx.within hcnt hu hf
  have hs := Sibling.take (i:=d+t+1) H.std
  have hl : d+t < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨w,hw⟩ := o_psi_sub (consistent hs.1 hs.2) hl
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl)] at hw
  apply weak.unsplit
  refine ⟨P,[],R,_,w,by rw [hL,hw],hR,?_⟩
  intro b a hb
  obtain ⟨k,hk,hle,eq⟩ := hall _ hb
  have hc := cl_mem_children hk
  have hlk := child_mid H.std hu hc hle
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hrk := (h.rank _ (by omega : j+s < M.length)).2.1 k hc cnt.1 cnt.2
  have small := (h.rank _ (mem_children hc).2).1.trans hrk
  have hlow := child_below_parent H h hh ctx.prior hc small ctx.small (hlk.trans_lt hy)
  obtain ⟨v,heq⟩ := o_psi_sub h.cons (mem_children hc).2
  rw [sf_ot (h.sub _ (mem_children hc).2 (small.trans ctx.small)),← eq] at heq
  cases heq
  refine ⟨psi_lt_psi_z_iff.mpr (.inl ?_),fun _ hge => (hlow.not_ge hge).elim⟩
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+t))
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hma := anc0_of_par M 1 m (d+t) hp
  have hmx := anc0_par hma (par_lt _ _ _ _ hp).ne ha'
  have l : m < d+s := lt_of_le_of_ne hmx.le (by intro e;subst m;omega)
  have hgt := strict_ancestor H.std hv (by omega : d+t < d+t+1) (by omega) hp
  have hL := (mem_children ha).2
  have hw := (le1_window hL hma).mp (le1_par1_up
    (le1_self ((par_lt _ _ _ _ hp).trans hL)) hp hL)
  have hg := (le1_window (by omega : d+s < M.length) hmx).mpr
    (fun u hu hv hn => hw u hu (hv.trans (anc0_of_child ha)) hn)
  obtain ⟨m',hg',he',hv'⟩ := g.guard H.std hv ctx.within hg l
  exact ((child_ceiling H h hh ctx.prior hg' hc small ctx.small (by omega) (by omega)).trans_eq hv').trans_lt hgt

theorem quiet_strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (path : Quiet M (d+t) (d+s)) :
    (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) := by
  suffices ∀ a, Quiet M (d+t) a → ∀ u, a = d+u → Stage M p n rk d j t u true →
      (valuation M).o (j+u) < (valuation (M.take (d+t+1))).o a from this _ path s rfl ctx
  intro a path
  induction path with
  | here =>
    intro u he tr
    have := tr.within
    omega
  | @step x c hc hz he sub ih =>
    intro u hx tr
    subst x
    by_contra! rev
    have weak := Stage.tie_or_bad H hv h hh tr rev
    rcases lt_or_eq_of_le sub.ancestor.le with lt|e
    case inr =>
      subst c
      exact weak.direct H hv h hh tr hc hz he
    have hcl := zero_take hc hz lt
    have eq := weak.propagate H hv tr hcl sub.ancestor he
    obtain ⟨A,hA⟩ := old_last hcl sub.visible
    obtain ⟨_,_,_,right,_⟩ := Chain.align_kids H.std hv tr.window tr.within hA
    have hm : shk d (j-d) c ∈ CL M (j+u) := by simp [right]
    have := (mem_children hc).1
    have := tr.window.before
    have := tr.window.size
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
    rw [show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega] at hm eq
    have cnt : Counted M (j+u) (j+v) := of_decide_eq_true (List.mem_filter.mp hm).2
    have hr := (h.rank _ (by omega : j+u < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
    exact (ih v rfl (tr.desc (by omega) hr)).ne eq

#print axioms quiet_strict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

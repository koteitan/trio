import Inverse.VaultReturnNarrow

/-! # Equality at a closed right subtree

When the right difference is outside a subtree, equality propagates
through every counted edge. A counted path to the left difference
therefore forces strict inequality.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {mode call : Bool}

theorem Trial.desc (ctx : Trial M p n rk d j t s mode) (hu : u < t)
    (hr : rk call (j+u) < rk mode (j+s)) : Trial M p n rk d j t u call := by
  have before : Before M p rk (rk call (j+u)) := by
    intro _ _ _ nn h
    exact ctx.prior nn (h.trans hr)
  have inside : Inside M d j t rk (rk call (j+u)) := by
    intro b a ha h
    exact ctx.inside b a ha (h.trans hr)
  refine ⟨ctx.window,hu,hr.trans ctx.small,before,inside,?_⟩
  rcases ctx.cause with h|⟨e,back,g,hl⟩
  · obtain ⟨b,src,le,lt⟩ := h.source
    exact .inl ⟨h.gap,⟨b,src,hr.le.trans le,lt⟩,hu,before,inside⟩
  exact .inr ⟨e,back,g,hr.le.trans hl⟩

theorem need_path (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (need : Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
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
    obtain ⟨L,R,left,right,_⟩ := Split.align_kids H.std hv g ctx.within he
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
    have eq := old_index H.std hv g hc hem
    have hs := Sibling.take (i:=d+t+1) H.std
    have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
    obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
    rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
    exact (hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)).elim



theorem eq_rows {P L : List T} {v : T} (hl : Row L) (hr : Row P)
    (he : spArg v z (sumN L) = spArg v z (sumN P))
    (h : Divergence.Ordered v L P) : L = P := by
  rcases h with ⟨l,rfl⟩|h
  · cases l with
    | nil => simp
    | cons c l =>
      obtain ⟨_,w,b,rfl⟩ := hl.1 c (by simp)
      obtain ⟨hs,hp⟩ := row_append (a:=v) hl
      rw [hp] at he
      exact ((lt_step (hs.1 _ List.mem_cons_self).1 z).trans_le
        (larger hs.1 hs.2) |>.ne he.symm).elim
  exact ((Divergence.compare hl hr h).ne he.symm).elim

theorem closed_tie (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true)
    (hn : ¬ Anc0 M (j+s) (j+t))
    (eq : (valuation M).o (j+s) = (valuation (M.take (d+t+1))).o (d+s)) :
    kids (M.take (d+t+1)) (d+s) = kids M (j+s) := by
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
  rw [he,o_cl_eq hc hg hll] at eq
  obtain ⟨hv',he',_⟩ := psi.inj eq
  rw [← hv'] at he'
  apply eq_rows hleft hright he'.symm
  exact (Split.from_children H hv h g hst ctx.inside hleft hright _).resolve_right
    (fun need => hn (need_path H hv h hh ctx need))

theorem matched_row (H : Data M p) (hv : Prior M)
    (g : Cut.Split M d j t) (hst : s < t)
    (hn : ¬ Anc0 M (j+s) (j+t))
    (he : kids (M.take (d+t+1)) (d+s) = kids M (j+s)) :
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

inductive Visible (M : Mat) (k : Nat) : Nat → Prop
  | here : Visible M k k
  | step {x c : Nat} (hc : c ∈ CL M x) (path : Visible M k c) : Visible M k x

theorem visible_ne (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true)
    (hn : ¬ Anc0 M (j+s) (j+t))
    (path : Visible (M.take (d+t+1)) (d+t) (d+s)) :
    (valuation M).o (j+s) ≠ (valuation (M.take (d+t+1))).o (d+s) := by
  suffices ∀ a, Visible (M.take (d+t+1)) (d+t) a →
      ∀ u, a = d+u → Trial M p n rk d j t u true → ¬ Anc0 M (j+u) (j+t) →
        (valuation M).o (j+u) ≠ (valuation (M.take (d+t+1))).o a by
    exact this _ path _ rfl ctx hn
  intro a path
  induction path with
  | here =>
    intro u he ctx
    have := ctx.within
    omega
  | @step x c hc _ ih =>
    intro u he tr stop eq
    subst x
    have := tr.within
    have := tr.window.size
    have := tr.window.before
    obtain ⟨er,hall⟩ := matched_row H hv tr.window tr.within stop (closed_tie H hv h hh tr stop eq)
    obtain ⟨hl,ho⟩ := hall c hc
    have hxc := (mem_children (cl_mem_children hc)).1
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
    have hm : j+v ∈ CL M (j+u) := by
      rw [er,show j+v = shk d (j-d) (d+v) by rw [shk,if_pos (by omega)];omega]
      exact List.mem_map_of_mem hc
    have hmem := cl_mem_children hm
    have cnt : Counted M (j+u) (j+v) := of_decide_eq_true (List.mem_filter.mp hm).2
    have hr := (h.rank _ (by omega : j+u < M.length)).2.1 _ hmem cnt.1 cnt.2
    rw [show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega] at ho
    exact ih v rfl (tr.desc (by omega) hr) (fun ha => stop ((anc0_of_child hmem).trans ha)) ho

#print axioms closed_tie
#print axioms visible_ne
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

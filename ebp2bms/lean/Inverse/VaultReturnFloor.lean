import Inverse.VaultReturnFresh

/-! # An old child cannot trigger a rewrite after a subscript drop
when the new column is a sibling

Its own counted children are already present, so a nonempty list
forces its subscript to be frozen on both sides. An empty list
gives a zero argument.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem closed_children (hu : u ∈ children M y) (hc : c ∈ children M y)
    (hcu : c < u) (hk : k ∈ CL M c) : k ∈ CL (M.take u) c := by
  have hm := cl_mem_children hk
  have hh := ASib.child_lt_next_sib hc hu hcu hm
  have hcnt : Counted M c k := of_decide_eq_true (List.mem_filter.mp hk).2
  have he : children (M.take u) k = children M k := by
    rw [children_take,List.filter_eq_self]
    intro a ha
    apply decide_eq_true
    by_contra! hn
    have hca := (anc0_of_child hm).trans (anc0_of_child ha)
    exact not_anc_sib hc hu hcu.ne (anc_between hca u hcu.le hn)
  have htop : topped (M.take u) k = topped M k := by
    unfold topped
    rw [he]
    cases e : (children M k).getLast? with
    | none => rfl
    | some a =>
      have ha := List.mem_of_getLast? e
      rw [← he,children_take,List.mem_filter] at ha
      simp only [col_take M (of_decide_eq_true ha.2 : a < u),bump_take M hh]
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨hm,decide_eq_true hh⟩,decide_eq_true ?_⟩
  unfold Counted
  rw [col_take M hh,bump_take M hcu,htop]
  refine ⟨hcnt.1,fun h => hcnt.2 ⟨?_,h.2⟩⟩
  obtain ⟨w,hw,hw'⟩ := (isUpg_take M (mem_children hu).2.le k).mp h.1
  unfold isUpg
  exact List.any_eq_true.mpr ⟨w,List.mem_range.mpr (by have := (mem_children hu).2;omega),decide_eq_true hw'⟩

theorem index_fixed (hs : standard M) (hv : Prior M) (hu : u ≤ M.length)
    (hn : CL (M.take u) c ≠ []) : (valuation M).v c = (valuation (M.take u)).v c := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨A,B,he⟩ := List.append_of_mem hk
  exact (extend hs hv hu he).choose_spec.2.2

theorem closed_index (hs : standard M) (hv : Prior M) (g : Cut.Split M d j t)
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

theorem at_place {A B : List Nat} {P L : List T} {c : Nat} {v : T} {f : Nat → T}
    (he : (A ++ c::B).map f = P ++ v::L) (hlen : P.length = A.length) :
    f c = v ∧ B.map f = L := by
  have h := congrArg (List.drop P.length) he
  rw [List.drop_left,List.map_append,List.map_cons,
    show P.length = (A.map f).length by rw [List.length_map,hlen],List.drop_left] at h
  exact List.cons.inj h

/-- If an argument from the last common child could trigger a rewrite,
its subscript would agree, contrary to the strict loss in Need.rewrite. -/
theorem old_trigger (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true)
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
  obtain ⟨L,R,hL,hR,_⟩ := Split.align_kids H.std hv g ctx.within he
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
  have eq := closed_index H.std hv g hu hc hn
  have hs := Sibling.take (i:=d+t+1) H.std
  have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
  exact hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)

theorem direct_cases (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (hu : j+t ∈ children M (j+s)) :
    Fresh M d j t s ∨ ∃ k ∈ CL M (j+s), j+t ≤ k ∧
      (valuation M).v (j+s) ≤ (valuation M).v k ∧ CL M k ≠ [] := by
  cases bad.need with
  | fresh P l r x sz hL hR =>
    exact .inl ⟨P,l,x::r,sz,hL,hR,List.cons_ne_nil _ _⟩
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    have hy' := (z_le _).trans_lt hy
    rcases List.mem_cons.mp hm with e|he
    · subst x
      exact (old_trigger H hv h hh ctx hu sz hL hR hy' hlt).elim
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
    obtain ⟨ea,ey,_⟩ := psi.inj ho
    refine .inr ⟨k,hc,hk _ hle,hsub.trans_eq ea,?_⟩
    intro hem
    rw [hem] at ey
    exact hy'.ne ey.symm

theorem direct_low (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : d+t ∈ CL (M.take (d+t+1)) (d+s)) (hu : j+t ∈ children M (j+s)) :
    entry M 1 (j+s) ≤ entry M 1 (j+t) := by
  by_contra! hy
  rcases direct_cases H hv h hh ctx bad hu with hf|⟨k,hk,hle,hge,_⟩
  · exact fresh_low H hv h hh ctx bad ha hu hy hf
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hc := cl_mem_children hk
  have he := AQS.sib_colLe X.loc.1 hu hc hle
  rw [entry_col M k,entry_col M (j+t)] at he
  simp only [colLe] at he
  have := X.r0p _ _ (mem_children_iff.mp hu).2
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have hr := (h.rank _ ((mem_children hu).1.trans ctx.window.size)).2.1 _ hc cnt.1 cnt.2
  exact hge.not_gt (child_below_parent H h hh ctx.prior hc
    ((h.rank _ (mem_children hc).2).1.trans hr) ctx.small (by omega))

#print axioms closed_index
#print axioms direct_cases
#print axioms direct_low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

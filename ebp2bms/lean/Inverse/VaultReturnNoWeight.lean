import Inverse.VaultReturnRowOrder

/-! # Eliminate the weight case by strict comparisons of lower outputs

The first difference lies under a common bump on the left. That
row contributes a strictly smaller power on the right. All powers
on the right are decreasing, so later bumps cannot close the gap.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


open BumpAt

theorem active_bump (hs : standard M) (g : Chain M d j t) (hst : s < t)
    (h : New M (j+s) (j+t)) :
    ∃ c ∈ bumps (M.take (d+t)) (d+s), Anc0 M c (d+t) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have := g.before
  have H := Chain.weight_depth hs g hst h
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
  refine ⟨c,mem_bumps.mpr ⟨?_,?_⟩,hca⟩
  · rw [children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true hct⟩
  rw [col_take M hct,bump_take M (by omega : d+s < d+t)]
  exact eh.mp (before_bump hs hb he hcr.1 hcb)

theorem bumps_extend (ha : x < a) (M : Mat) :
    ∃ L, bumps M x = bumps (M.take a) x ++ L := by
  obtain ⟨L,he,_⟩ := RowCut.kids M x a
  unfold bumps
  rw [he,List.filter_append]
  refine ⟨_,congrArg (· ++ _) (List.filter_congr ?_)⟩
  intro k hk
  have := (mem_children hk).2
  rw [List.length_take] at this
  rw [col_take M (by omega : k < a),bump_take M ha]

theorem common_bumps (g : Chain M d j t) (hst : s < t) :
    bumps (M.take (j+t)) (j+s) = (bumps (M.take (d+t)) (d+s)).map (shk d (j-d)) := by
  have := g.before
  have e := g.kids (by omega : d ≤ d+s) (by omega)
  have hs : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  rw [hs] at e
  unfold bumps
  rw [e,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro c hc
  obtain ⟨hxc,hcl⟩ := mem_children hc
  rw [List.length_take] at hcl
  have eq := g.raised (by omega : d ≤ d+s) (by omega) (by omega : d ≤ c) (by omega)
  rw [hs] at eq
  have hl : shk d (j-d) c < j+t := by rw [shk,if_pos (by omega)];omega
  simp only [Function.comp_apply,col_take M hl,bump_take M (by omega : j+s < j+t),
    col_take M (by omega : c < d+t),bump_take M (by omega : d+s < d+t),eq]

theorem leading_one {A : List Nat} {L R : List T} {f w : Nat → T}
    (hL : ∀ x ∈ one :: (A.map f ++ L), Single x) (hR : Row (A.map w ++ R))
    (le : ∀ i ∈ A, w i ≤ f i) (lt : ∃ i ∈ A, w i < f i) :
    sumN (one :: (A.map w ++ R)) < sumN (one :: (A.map f ++ L)) := by
  obtain ⟨i,hi,hlt⟩ := lt
  obtain ⟨P,l,r,x,y,hl,hr,lt⟩ := RowCut.mismatch le (fun he => hlt.ne (he _ hi))
  rw [hl,List.append_assoc,List.cons_append] at hL ⊢
  rw [hr,List.append_assoc,List.cons_append] at hR ⊢
  have hR' : ∀ a ∈ one :: (P ++ y::(r ++ R)), Single a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨rfl,z,z,rfl⟩
    exact hR.1 a ha
  apply sum_strict _ hL hR'
  refine ⟨one::P,x,l ++ L,y::(r ++ R),rfl,rfl,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact lt
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp hR.2).2.1).1 u hu).trans_lt lt

theorem weight_formula (M : Mat) (x : Nat) :
    weight (RowsAt M x) = omega (sumN (one :: (bumps M x).map (term M))) := by
  rw [RowsAt,blocks,weight,List.map_map]
  rfl

theorem Stage.strict_rows (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (sharp : Sharp M rk (rk false (j+s)))
    (v : BumpAt M p n rk (j+s))
    (active : ∃ c ∈ bumps (M.take (d+t)) (d+s), Anc0 M c (d+t))
    (pl : Pieces (RowsAt (M.take (d+t+1)) (d+s))) :
    weight (RowsAt M (j+s)) < weight (RowsAt (M.take (d+t+1)) (d+s)) := by
  have g := ctx.window
  have hst := ctx.within
  have := g.before
  have := g.size
  let A := bumps (M.take (d+t)) (d+s)
  let f := term (M.take (d+t+1))
  let w := term M ∘ shk d (j-d)
  obtain ⟨L,left⟩ := bumps_extend (by omega : d+s < d+t) (M.take (d+t+1))
  rw [List.take_take,min_eq_left (by omega)] at left
  obtain ⟨R,right⟩ := bumps_extend (by omega : j+s < j+t) M
  rw [common_bumps g hst] at right
  have hL : ∀ x ∈ one :: (bumps (M.take (d+t+1)) (d+s)).map f, Single x := by
    have ht := pl.terms
    rw [RowsAt,blocks,List.map_map] at ht
    exact ht
  have hR := v.terms H hv h hh sharp
  have cmp (c) (hc : c ∈ A) : w c ≤ f c ∧ (Anc0 M c (d+t) → w c < f c) := by
    obtain ⟨hm,ec⟩ := mem_bumps.mp hc
    obtain ⟨hl,hl'⟩ := mem_children hm
    rw [List.length_take] at hl'
    rw [children_take,List.mem_filter] at hm
    rw [col_take M (by omega : c < d+t),bump_take M (by omega : d+s < d+t)] at ec
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
    have e : shk d (j-d) (d+u) = j+u := by rw [shk,if_pos (by omega)];omega
    have hb : Under M (j+s) (j+u) := by
      apply mem_bumps.mp
      rw [right,← e]
      exact List.mem_append_left _ (List.mem_map_of_mem hc)
    have hb' : Under (M.take (d+t+1)) (d+s) (d+u) := by
      apply mem_bumps.mp
      rw [left]
      exact List.mem_append_left _ hc
    obtain ⟨le,lt⟩ := RowCut.at_bump H hv h hh ctx v sharp (by omega : u < t) ⟨hm.1,ec⟩ hb
    have hr := isOT_sumN _ (fun _ ht => ((v.row H hv h hh hb).1 _ ht).1)
    have hl := isOT_sumN (rowAt (M.take (d+t+1)) (d+u))
      (fun _ ht => (pl _ (List.mem_map_of_mem (mem_bumps.mpr hb')) _ ht).1)
    unfold w f
    rw [Function.comp_apply,e]
    exact ⟨omega_le_omegaO hr hl le,fun path => omega_lt_omega hr hl (lt path)⟩
  obtain ⟨c,hc,path⟩ := active
  rw [weight_formula,weight_formula]
  have hR' : ∀ x ∈ one :: (bumps M (j+s)).map (term M), Single x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨rfl,z,z,rfl⟩
    exact hR.1 _ hx
  apply omega_lt_omega (isOT_sumN _ (fun _ ht => (hR' _ ht).1))
    (isOT_sumN _ (fun _ ht => (hL _ ht).1))
  rw [left,List.map_append] at hL ⊢
  rw [right,List.map_append,List.map_map] at hR ⊢
  exact (leading_one hL hR (fun _ h => (cmp _ h).1) ⟨c,hc,(cmp c hc).2 path⟩)

theorem Stage.no_weight (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (sharp : Sharp M rk (rk false (j+s))) :
    ¬ WeightCase M d j t s := by
  intro bad
  obtain ⟨pl,_,rev⟩ := ctx.weights H hv h bad
  exact rev.not_gt (ctx.strict_rows H hv h hh sharp (ctx.bump bad)
    (active_bump H.std ctx.window ctx.within bad.new) pl)

theorem Stage.strict_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (hb : Under M (d+s) b) (path : Anc0 M b (d+t)) :
    (valuation M).v (j+s) < (valuation (M.take (d+t+1))).v (d+s) := by
  obtain ⟨ha,eb⟩ := hb
  have g := ctx.window
  have hst := ctx.within
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hz := X.loc.2.2.1 _ _ ha eb
  have h₁ : entry M 1 (j+s) ≠ 0 := by
    rw [← (g.same s hst).2.1]
    exact fun h => (X.r12 _ h).symm.trans hz |> Nat.zero_ne_one
  have h₂ : entry M 2 (j+s) ≠ 0 := by rw [← (g.same s hst).2.2,hz];decide
  have hi : rk false (j+s) < rk true (j+s) :=
    (h.rank _ (by have := g.size;omega : j+s < M.length)).1
  have hr := hi.trans ctx.small
  have hl := g.size
  have hdj := g.before
  have hM : j+s < M.length := by omega
  have hk := ((h.rank _ hM).2.2 h₁).2.2 h₂
  have hp : Pieces (blocks M (valuation M) (j+s)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((hk c hc hb k hm).trans hr),o_psi_form h.cons (mem_children hm).2⟩)
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hL : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hrows := g.same s hst
  have hr' : isOT (bumpW M (valuation M) (j+s)) = true := by rw [bump_weight hp];exact hp.ot
  have pr : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o hc hg (mem_children hm).2)
  have hle : bumpW M (valuation M) (j+s) <
      bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s) := by
    rcases lt_or_eq_of_le path.le with lt|eq
    · have sub := ctx.desc hst hi
      have v : BumpAt M p n rk (j+s) :=
        ⟨h₁,by rw [← (g.same s hst).2.2,hz],hr,sub.prior,sub.lower⟩
      rw [bump_weight hp,bump_weight pr]
      apply sub.strict_rows H hv h hh _ v _ pr
      · intro _ _ _ _ win hu small
        exact sharp win hu (small.trans hi)
      refine ⟨b,mem_bumps.mpr ⟨?_,?_⟩,path⟩
      · rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true lt⟩
      rw [col_take M lt,bump_take M (by omega : d+s < d+t)]
      exact eb
    subst b
    have hn : ¬ New M (j+s) (j+t) := by
      intro hn
      have := Chain.weight_depth H.std g hst hn
      have := e0_of_col eb
      omega
    exact Chain.strict_weight H.std hv g hst ha eb hn hp (by
      intro c hc hb k hm a hsa hat heq
      have ht := hk c hc hb k hm
      rw [show k = j+(a-d) by omega] at ht ⊢
      have aux : (valuation M).o (j+(a-d)) ≤ (valuation (M.take (d+t+1))).o (d+(a-d)) :=
        ctx.inside true (a-d) (by omega) (ht.trans hi)
      rwa [show d+(a-d) = a by omega] at aux)
  have ol : isOT (bumpW (M.take (d+t+1)) (valuation (M.take (d+t+1))) (d+s)) = true := by
    rw [bump_weight pr]
    exact pr.ot
  unfold bumpW at hr' ol
  have hopt := opt h hM hr
  have eq := g.parents H.std hv hst
  rw [(h.cons _ hM).2,(hc _ hL).2,vRhs,vRhs,
    entry_take M 1 (by omega : d+s < d+t+1),entry_take M 2 (by omega : d+s < d+t+1),
    hrows.2.1,hrows.2.2,if_neg h₁,if_neg h₂,if_neg h₁,if_neg h₂,
    sf_ot (isOT_add hopt hr'),eq,sf_ot (isOT_add (vOpt_ot hg hL) ol)]
  exact add_lt_add_left _ hle


#print axioms Stage.strict_bump
#print axioms Stage.no_weight
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.Cut

/-! # The inverse through psi_0(Omega_omega + omega)

A zero column separates adjacent summands. `Tree.join` uses this to prove
descent and cofinality throughout a sum, including all further expansions.
`line_tree` applies it to the finite multiples in the fundamental sequences
below `ceiling`. See Stack.md for the domain and the remaining problem.
-/
namespace Ytosk.Inverse.Stack
open T Relation Witness
open Googology Googology.Notation.ExBuchholz

/-- The values of the roots are unchanged if a prefix is inserted.
The quantification over prefixes allows repeated concatenation. -/
structure Roots (M : Mat) (t : T) : Prop where
  ot : isOT t = true
  single : ∀ q ∈ summands t, Single q
  dec : (summands t).Pairwise (fun a b => b ≤ a)
  eq : ∀ P : Mat, ∀ ρ r, Cons (P ++ M) ρ → Rk (P ++ M) r →
    (roots M).map (fun i => ρ.o (P.length+i)) = summands t

theorem Roots.value {M : Mat} {t : T} (h : Roots M t) (hs : Std M) (hn : M ≠ SRO) :
    evaluate M = t := by
  obtain ⟨ρ, r, hc, hr, he⟩ := evaluate_val hs hn
  have e : (roots M).map ρ.o = summands t := by simpa using h.eq [] ρ r hc hr
  have h1 : ∀ i ∈ roots M, Single (ρ.o i) := by
    intro i hi; apply h.single; rw [← e]; exact List.mem_map_of_mem hi
  rw [← he, root_eq_roots h1 (by rw [e]; exact h.dec), e]
  exact eq_of_summands (sumN_dec _ h.single h.dec).2

theorem Roots.atom {M : Mat} {t : T} (h : Single t)
    (e : ∀ P : Mat, ∀ ρ r, Cons (P ++ M) ρ → Rk (P ++ M) r →
      (roots M).map (fun i => ρ.o (P.length+i)) = [t]) : Roots M t := by
  have hs : summands t = [t] := by obtain ⟨_, a, b, rfl⟩ := h; rfl
  exact ⟨h.1, by rw [hs]; simpa, by rw [hs]; simp, by rw [hs]; exact e⟩

theorem Roots.two {M : Mat} (hm : Std2 M) : Roots M (ev2r M) := by
  have hi := std2_inv2 hm
  have hs : ∀ t ∈ (roots M).map (o2r M), Single t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact single_o2r hi.g2 i
  have e : summands (ev2r M) = (roots M).map (o2r M) := (sumN_dec _ hs hi.rd).2
  refine ⟨ev2r_ot hi, by rwa [e], by rw [e]; exact hi.rd, ?_⟩
  intro P ρ r hc _
  obtain ⟨_, hr⟩ := rk_std (Interval.standard hm).1 (Interval.standard hm).2
  have hu := cons_unique (Blocks.suffix_cons hi hc) (Interval.cons2 hi) hr
  rw [e]
  exact List.map_congr_left fun i h => (hu i (mem_roots.mp h).1).1

theorem Roots.join {M N : Mat} {t u : T} (h : Roots M t) (g : Roots N u)
    (hz : col N 0 = (0,0,0)) (hl : ∀ q ∈ summands t, head u ≤ q) :
    Roots (M ++ N) (app t u) := by
  refine ⟨isOT_app_of h.ot g.ot hl, ?_, ?_, ?_⟩
  · rw [summands_app]
    intro q hq
    exact (List.mem_append.mp hq).elim (h.single q) (g.single q)
  · rw [summands_app, List.pairwise_append]
    exact ⟨h.dec, g.dec, fun a ha b hb => le_trans (summands_le_head g.ot _ hb) (hl a ha)⟩
  intro P ρ r hc hr
  rw [← List.append_assoc] at hc hr
  have he : (roots M).map (fun i => ρ.o (P.length+i)) = summands t := by
    by_cases hem : N = []
    · rw [hem, List.append_nil] at hc hr
      exact h.eq P ρ r hc hr
    let L := P ++ M
    have hk : col (L ++ N) L.length = (0,0,0) := by
      rw [col, TRIO.getD_app_right L N le_rfl, Nat.sub_self]; exact hz
    have hlen : L.length < (L ++ N).length := by
      simp only [List.length_append]; have := List.length_pos_iff.mpr hem; omega
    have hR := rk_take_root hk hlen hr
    have hC := cons_of_rk hR
    have hh := take_root_agree hk hlen hc hC hR
    rw [List.take_left] at hR hC hh
    rw [← h.eq P _ _ hC hR]
    apply List.map_congr_left
    intro i hi
    exact (hh (P.length+i) (by unfold L; rw [List.length_append]; have := (mem_roots.mp hi).1; omega)).1.symm
  rw [Blocks.root_list, List.map_append, he, summands_app, ← g.eq (P ++ M) ρ r hc hr]
  simp [List.map_map, Function.comp_def, Nat.add_assoc]

/-- A tree with a certified value and cofinal, strictly smaller children. -/
inductive Tree : Mat → T → Prop
  | node {M t} (f : Nat → T) (hs : Std M) (hn : M ≠ SRO) (roots : Roots M t)
      (kids : ∀ n, M ≠ [] → Tree (expand M n) (f n))
      (lt : ∀ n, M ≠ [] → f n < t)
      (cof : ∀ y, isOT y = true → y < t → ∃ n, y ≤ f n) : Tree M t

variable {M N : Mat} {t u : T}

theorem Tree.data (h : Tree M t) : Std M ∧ M ≠ SRO ∧ Roots M t := by
  cases h with | node _ hs hn hr => exact ⟨hs, hn, hr⟩

theorem Tree.eval (h : Tree M t) : evaluate M = t :=
  h.data.2.2.value h.data.1 h.data.2.1

theorem Tree.two (hm : Std2 M) : Tree M (ev2r M) := by
  suffices ∀ A : trio.State, Std2 A.1 → Tree A.1 (ev2r A.1) from
    this ⟨M, Interval.standard hm⟩ hm
  intro A
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    intro ha
    refine .node (fun n => ev2r (expand A.1 n)) A.2.1 A.2.2 (.two ha)
      (fun n he => ih (trio.step A n) ⟨he, n, rfl⟩ (.exp n ha))
      (fun n he => (twoRow_desc_inv (List.length_pos_iff.mpr he) (std2_inv2 ha) n).2) ?_
    intro y hy hl
    obtain ⟨n, _, hv, hn⟩ := Interval.eval_cof (A := A) (.inr ha) (Interval.val2 ha) hy hl
    rw [val_unique hv (Interval.val2 (.exp n ha))] at hn
    exact ⟨n, hn⟩

theorem Tree.join (h : Tree M t) (hp : Single t) (g : Tree N u)
    (hl : head u ≤ t) (hs : Std (M ++ N)) (hn : M ++ N ≠ SRO) : Tree (M ++ N) (app t u) := by
  induction g with
  | @node N u f hN hne hg kids lt cof ih =>
    have g : Tree N u := .node f hN hne hg kids lt cof
    by_cases he : N = []
    · subst N
      have e : u = z := g.eval.symm.trans rfl
      rw [e, List.append_nil, app_z_right]; exact h
    have hz : col N 0 = (0,0,0) := by
      have hh := TRIO.stps_head ((std_stts hN).resolve_left he)
      cases N <;> exact hh
    have heq (n : Nat) : expand (M ++ N) n = M ++ expand N n :=
      Blocks.step_append M ⟨N, hN, hne⟩ he n
    have hh : ∀ q ∈ summands t, head u ≤ q := by
      obtain ⟨_, a, b, rfl⟩ := hp
      intro q hq
      have eq : q = psi a b z := List.mem_singleton.mp hq
      rw [eq]; exact hl
    refine .node (fun n => app t (f n)) hs hn (h.data.2.2.join hg hz hh) ?_ ?_ ?_
    · intro n _
      have h1 := Std.exp n hs
      have h2 := expand_ne_SRO hs n
      rw [heq] at h1 h2 ⊢
      exact ih n he (le_trans (head_le_of_lt (lt n he)) hl) h1 h2
    · exact fun n _ => (app_lt_app_left_iff _).mpr (lt n he)
    · intro y hy hlt
      by_cases hyt : y ≤ t
      · exact ⟨0, le_trans hyt (le_app_self _ _)⟩
      have hh : app t z < y := by rw [app_z_right]; exact lt_of_not_ge hyt
      obtain ⟨v, rfl, _, _⟩ := between_app hh hlt.le
      obtain ⟨n, hv⟩ := cof v (isOT_app_right hy) ((app_lt_app_left_iff _).mp hlt)
      exact ⟨n, app_le_app_left _ hv⟩

theorem Tree.child (h : Tree M t) (he : M ≠ []) (n : Nat) :
    Tree (expand M n) (evaluate (expand M n)) ∧ evaluate (expand M n) < t := by
  cases h with
  | node f _ _ _ kids lt =>
    rw [(kids n he).eval]
    exact ⟨kids n he, lt n he⟩

theorem Tree.path (h : Tree M t) (A : trio.State) (ha : A.1 = M)
    {B : trio.State} (hr : ReflTransGen trio.Rel B A) : Tree B.1 (evaluate B.1) := by
  suffices ∀ X Y, ReflTransGen trio.Rel X Y → Tree Y.1 (evaluate Y.1) → Tree X.1 (evaluate X.1) by
    apply this _ _ hr
    rw [ha, h.eval]; exact h
  intro X Y hp
  induction hp with
  | refl => exact id
  | tail _ hr ih =>
    intro hy
    obtain ⟨he, n, rfl⟩ := hr
    exact ih (hy.child he n).1

def Tree.cut (h : Tree M t) : Cut where
  last := ⟨M, h.data.1, h.data.2.1⟩
  good B hr := by
    have hb := h.path _ rfl hr
    refine ⟨hb.data.2.2.ot, ?_⟩
    rintro _ ⟨he, n, rfl⟩
    exact (hb.child he n).2
  covers B hr y hy hl := by
    have hb := h.path _ rfl hr
    have he := Interval.not_empty hl
    generalize e : evaluate B.1 = b at hb hl
    cases hb with
    | node f _ _ _ kids _ cof =>
      obtain ⟨n, hn⟩ := cof _ hy hl
      exact ⟨n, by rw [(kids n he).eval]; exact hn⟩

def line (k : Nat) : Mat := highM.1 ++ List.replicate k (1,0,0)
def height (k : Nat) : T := psi z (app (psi wT z z) (natT k)) z
def summit : Mat := [(0,0,0),(1,1,1),(1,0,0),(2,0,0)]
def ceiling : T := psi z (app (psi wT z z) wT) z

theorem summit_std : Std summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 3 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  exact std_take (Std.exp 2 h6) 4 (by decide)

theorem summit_step (k : Nat) : expand summit k = line k := by
  change highM.1 ++ (List.range k).flatMap (fun a => [(1+a*0,0+a*0,0)]) = _
  simp [line]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; rfl

theorem summit_fs (k : Nat) : fs ceiling (natT k) = height k := by
  have hw : fs wT (natT k) = natT k := by
    have e := fs_succ_arg z z k
    change fs wT _ = mulT one k at e
    rw [e]
    clear e
    induction k with
    | zero => rfl
    | succ k ih => rw [mulT, ih]; rfl
  unfold ceiling height
  rw [fs]
  have ha : app (psi wT z z) wT ≠ z := by decide
  have hb : isSucc (app (psi wT z z) wT) = false := by decide
  have hc : cof (app (psi wT z z) wT) = .omega := by decide
  rw [if_neg ha, if_neg (by rw [hb]; simp), hc]
  simp only
  rw [fs_app _ (by decide), hw]

theorem height_ot (k : Nat) : isOT (height k) = true := by
  rw [← summit_fs]
  exact (fs_ot_lt (t := ceiling) (by decide) ⟨isOT_natT k, by
    rw [show cof ceiling = .omega by decide]; exact ⟨_, rfl⟩⟩).1

open Blocks (col_right ent_right kids)

theorem line_len (k : Nat) : (line k).length = 2+k := by
  simp [line, highM]; omega

theorem line_col (k : Nat) {i : Nat} (hi : i < 2+k) :
    col (line k) i = if i = 0 then (0,0,0) else if i = 1 then (1,1,1) else (1,0,0) := by
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i =>
      have h : i+2 = highM.1.length + i := by change i+2 = 2+i; omega
      rw [line, h, col_right]
      change col (List.replicate k (1,0,0)) i =
        if 2+i = 0 then _ else if 2+i = 1 then _ else _
      simp [col, List.getD_eq_getElem?_getD, show i < k by omega]; omega

theorem parent (k : Nat) {i : Nat} (hi : i < 2+k) (hp : 0 < i) :
    par (line k) 0 i = some 0 := by
  have he (j : Nat) (hj : 0 < j) (hl : j < 2+k) : entry (line k) 0 j = 1 := by
    change (col (line k) j).1 = _
    rw [line_col k hl, if_neg (by omega)]
    split <;> rfl
  exact (par0_spec _).mpr ⟨hp, by rw [he i hp hi]; exact Nat.zero_lt_one, fun j hj hj' => by
    rw [he i hp hi, he j hj (by omega)]⟩

theorem leaves (k : Nat) {i : Nat} (hi : i ≠ 0) : children (line k) i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨hl, hp⟩ := mem_children_iff.mp hj
  have := par_lt _ _ _ _ hp
  rw [line_len] at hl
  rw [parent k hl (by omega)] at hp
  exact hi (Option.some.inj hp).symm

theorem root_kids (k : Nat) :
    children (line k) 0 = 1 :: (List.range k).map (fun j => 2+j) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b h => by omega) List.pairwise_lt_range⟩
    intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; omega
  intro i
  rw [mem_children_iff, line_len, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨hi, hp⟩
    have := par_lt _ _ _ _ hp
    by_cases he : i = 1
    · exact .inl he
    exact .inr ⟨i-2, List.mem_range.mpr (by omega), by omega⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨by omega, parent k (by omega) (by omega)⟩
    · rw [List.mem_range] at hj
      exact ⟨by omega, parent k (by omega) (by omega)⟩

theorem line_roots (k : Nat) : roots (line k) = [0] := by
  apply eq_of_sorted_mem _ _ (roots_sorted _) (by simp)
  intro i
  rw [mem_roots, line_len, List.mem_singleton]
  constructor
  · rintro ⟨hi, hc⟩
    rw [line_col k hi] at hc
    split at hc
    · assumption
    · split at hc <;> contradiction
  · rintro rfl; exact ⟨by omega, rfl⟩

theorem line_single (k : Nat) : Single (height k) := ⟨height_ot k, _, _, rfl⟩

theorem line_roots_value (k : Nat) : Roots (line k) (height k) := by
  apply Roots.atom (line_single k)
  intro P ρ r hc _
  rw [line_roots, List.map_singleton]
  congr 1
  let L := P.length
  let A := P ++ line k
  have len : A.length = L + (2+k) := by rw [show A = _ from rfl, List.length_append, line_len]
  have e0 : col A L = (0,0,0) := col_right P (line k) 0
  have e1 : col A (L+1) = (1,1,1) := col_right P (line k) 1
  have hl (i : Nat) (hi : i < k) : col A (L+(2+i)) = (1,0,0) := by
    rw [show A = P ++ line k by rfl, show L = P.length by rfl, col_right, line_col k (by omega)]
    simp; omega
  have h0 : par A 0 (L+1) = some L :=
    (par0_spec _).mpr ⟨by omega, by rw [e0_of_col e0, e0_of_col e1]; decide, fun _ h j => by omega⟩
  have h1 : par A 1 (L+1) = some L := by
    rw [par, h0, climb, if_pos (by rw [e1_of_col e0, e1_of_col e1]; decide)]
  have hu : isUpg A (L+1) = false := by
    simp only [isUpg, List.any_eq_false, List.mem_range]
    intro j hj
    rw [decide_eq_true_eq]
    intro he
    obtain ⟨m, hm, hk, _⟩ := upg_spec he
    rw [h1] at hk
    cases hk
    have := par_lt _ _ _ _ hm
    obtain ⟨ha, hb⟩ := upg_e12 he
    by_cases hj1 : j = L+1
    · subst j; exact hb (e2_of_col e1)
    rw [show j = L+(2+(j-L-2)) by omega] at ha
    exact ha (e1_of_col (hl _ (by omega)))
  have hv : ρ.v L = z := by
    have := (hc L (by change L < A.length; omega)).2
    rw [vRhs, if_pos (e1_of_col e0)] at this
    exact this
  have hleaf (j : Nat) (hj : j ≠ 0) : children A (L+j) = [] := by
    unfold A L; rw [kids, leaves k hj]; rfl
  have hfirst : cnt A ρ L (L+1) = psi wT z z := by
    obtain ⟨ho, hv'⟩ := hc (L+1) (by change L+1 < A.length; omega)
    change ρ.v _ = vRhs A _ _ at hv'
    change ρ.o _ = oRhs A _ _ at ho
    rw [vRhs, e1_of_col e1, e2_of_col e1, if_neg (by decide), if_neg (by decide),
      h1, vOpt, hv, hleaf _ (by decide)] at hv'
    rw [oRhs, hv', hleaf _ (by decide)] at ho
    rw [cnt, e1, hu, bump, e0_of_col e0, e1_of_col e0, if_neg (by decide), if_neg (by simp), ho]
    simp only [List.map_nil]; decide +kernel
  have hrest (j : Nat) (hj : j < k) : cnt A ρ L (L+(2+j)) = one := by
    obtain ⟨ho, hv'⟩ := hc (L+(2+j)) (by change L+(2+j) < A.length; omega)
    change ρ.v _ = vRhs A _ _ at hv'
    change ρ.o _ = oRhs A _ _ at ho
    rw [vRhs, if_pos (e1_of_col (hl j hj))] at hv'
    rw [oRhs, hv', hleaf _ (by omega)] at ho
    have hn : isUpg A (L+(2+j)) = false := by
      simp only [isUpg, List.any_eq_false]
      intro i _
      rw [decide_eq_true_eq]
      exact fun h => upg_ne_e2z h (e2_of_col (hl j hj))
    rw [cnt, hl j hj, hn, bump, e0_of_col e0, e1_of_col e0, if_neg (by decide), if_neg (by simp), ho]
    rfl
  have hh : (children A L).map (cnt A ρ L) = psi wT z z :: List.replicate k one := by
    have e : children A L = (children (line k) 0).map (fun i => L+i) := kids P (line k) 0
    rw [e, root_kids, List.map_cons, List.map_cons, hfirst, List.map_map, List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp]
    exact hrest j (by simpa using hj)
  have es : sumN (psi wT z z :: List.replicate k one) = app (psi wT z z) (natT k) := by
    clear * - k
    induction k with
    | zero => rw [natT, app_z_right, List.replicate_zero, sumN_single (x := psi wT z z) (by decide)]
    | succ k ih =>
      rw [List.replicate_succ', ← List.cons_append, sumN_snoc, ih]
      have hot := isOT_arg (height_ot k)
      change isOT (app _ _) = true at hot
      rw [sf_ot (isOT_add hot isOT_one), add_one_eq_succ hot, succ, app_assoc]
      have e := nT_succ k
      rw [Interval.nT_nat, Interval.nT_nat] at e
      rw [e]; rfl
  change ρ.o L = height k
  have ho : ρ.o L = oRhs A ρ L := (hc _ (by change L < A.length; omega)).1
  rw [ho, oRhs, hv, hh, es]
  exact sf_ot (height_ot k)

theorem line_std (k : Nat) : Std (line k) := by
  rw [← summit_step]; exact .exp k summit_std

theorem line_ne (k : Nat) : line k ≠ SRO := by
  rw [← summit_step]; exact expand_ne_SRO summit_std k

theorem copies (k n : Nat) :
    expand (line (k+1)) n = (List.range n).flatMap (fun _ => line k) := by
  have hl := line_len (k+1)
  have hc := line_col (k+1) (i := (line (k+1)).length-1) (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hc
  have ht : TRIO.srow (line (k+1)) ((line (k+1)).length-1) = 0 := by
    unfold TRIO.srow
    rw [← entry_eq, ← entry_eq, e2_of_col hc, e1_of_col hc]; rfl
  rw [expand_eq_gexp_t0 _ n (by omega) (fun h => by
    have he := h.1; rw [← entry_eq, e0_of_col hc] at he; contradiction)
    (r := 0) (by rw [ht]; exact parent _ (by omega) (by omega)) ht]
  have eq (i : Nat) :
      TRIO.gcopy (line (k+1)) 0 ((line (k+1)).length-1-0) 0 0 i = line k := by
    apply List.ext_getElem (by rw [TRIO.gcopy_len, line_len, line_len]; omega)
    intro j hj hj'
    have hjk := hj'
    rw [line_len] at hjk
    unfold TRIO.gcopy
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add, Nat.mul_zero,
      ite_self, Nat.add_zero, ← entry_eq, ← col_eq_entries]
    rw [line_col _ (by omega), ← line_col k hjk]
    simp [col, List.getD_eq_getElem?_getD, hj']
  simp only [TRIO.gexp, TRIO.gcopies, List.take_zero, List.nil_append, eq]

theorem line_step (k n : Nat) :
    expand (line (k+1)) (n+1) = line k ++ expand (line (k+1)) n := by
  rw [copies, copies, Nat.add_comm n 1, List.range_add, List.flatMap_append, List.flatMap_map]
  simp

theorem line_fs (k n : Nat) : fs (height (k+1)) (natT n) = mulT (height k) n := by
  have e := nT_succ k
  rw [Interval.nT_nat, Interval.nT_nat] at e
  unfold height
  rw [e, succ, ← app_assoc, fs_succ_arg]

theorem height_cof (k : Nat) : cof (height (k+1)) = .omega := by
  have e := nT_succ k
  rw [Interval.nT_nat, Interval.nT_nat] at e
  unfold height
  rw [e, succ, ← app_assoc, cof_succ_arg]

theorem line_tree (k : Nat) : Tree (line k) (height k) := by
  induction k with
  | zero =>
    exact .node (fun n => ev2r (expand highM.1 n)) (line_std 0) (line_ne 0)
      (line_roots_value 0) (fun n _ => Tree.two (Interval.high_step n))
      (fun n _ => Interval.high_lt n) (fun _ hy hl => Interval.high_cof hy hl)
  | succ k ih =>
    refine .node (mulT (height k)) (line_std _) (line_ne _) (line_roots_value _) ?_ ?_ ?_
    · intro n _
      induction n with
      | zero =>
        rw [copies]
        exact Tree.two (Interval.high_step 0)
      | succ n ihn =>
        have hs := Std.exp (n+1) (line_std (k+1))
        have hn := expand_ne_SRO (line_std (k+1)) (n+1)
        rw [line_step] at hs hn ⊢
        refine ih.join (line_single k) ihn ?_ hs hn
        cases n
        · exact z_le _
        · exact le_refl _
    · intro n _
      rw [← line_fs]
      exact (fs_ot_lt (height_ot _) ⟨isOT_natT n, by rw [height_cof]; exact ⟨n, rfl⟩⟩).2
    · intro y hy hl
      obtain ⟨n, hn⟩ := fs_cof_omega _ (height_ot _) (height_cof k) y hy hl
      rw [line_fs] at hn
      exact ⟨n, hn.le⟩

set_option maxHeartbeats 1000000 in
theorem summit_eval : evaluate summit = ceiling := by decide

def top : trio.State := ⟨summit, summit_std, by decide⟩

theorem summit_child (n : Nat) : Tree (expand summit n) (evaluate (expand summit n)) := by
  rw [summit_step, (line_tree n).eval]
  exact line_tree n

theorem below_tree {B : trio.State} (h : TransGen trio.Rel B top) :
    Tree B.1 (evaluate B.1) := by
  suffices ∀ A C, TransGen trio.Rel C A → A = top → Tree C.1 (evaluate C.1) from this _ _ h rfl
  intro A C h
  induction h with
  | single hr =>
    rintro rfl
    obtain ⟨_, n, rfl⟩ := hr
    exact summit_child n
  | tail path hr _ =>
    rintro rfl
    obtain ⟨_, n, rfl⟩ := hr
    exact (summit_child n).path (trio.step top n) rfl path.to_reflTransGen

def segment : Cut where
  last := top
  good B hr := by
    rcases reflTransGen_iff_eq_or_transGen.mp hr with e | h
    · subst B
      refine ⟨?_, ?_⟩
      · change isOT (evaluate summit) = true
        rw [summit_eval]; decide
      rintro _ ⟨_, n, rfl⟩
      change evaluate (expand summit n) < evaluate summit
      rw [summit_eval, summit_step, (line_tree n).eval, ← summit_fs]
      exact (fs_ot_lt (t := ceiling) (by decide) ⟨isOT_natT n, by
        rw [show cof ceiling = .omega by decide]; exact ⟨n, rfl⟩⟩).2
    · exact (below_tree h).cut.good B .refl
  covers B hr y hy hl := by
    rcases reflTransGen_iff_eq_or_transGen.mp hr with e | h
    · subst B
      change y < evaluate summit at hl
      rw [summit_eval] at hl
      obtain ⟨n, hn⟩ := fs_cof_omega ceiling (by decide) (by decide) y hy hl
      refine ⟨n, ?_⟩
      change y ≤ evaluate (expand summit n)
      rw [summit_step, (line_tree n).eval, ← summit_fs]
      exact hn.le
    · exact (below_tree h).cut.covers B .refl y hy hl

open Term (exbOT exbOT_wf)
open Interval (rel_iff)

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit ↔ _
  rw [summit_eval]

theorem includes_blocks {A : trio.State} (h : Blocks.segment.Inside A) : segment.Inside A :=
  ReflTransGen.tail h ⟨by change summit ≠ []; decide, 1, rfl⟩

theorem includes {A : trio.State} (ha : Interval.Inside A) : segment.Inside A :=
  includes_blocks (Blocks.includes ha)

theorem extends_blocks {x : Term} {M : Mat} (h : Blocks.segment.run? x = some M) :
    segment.run? x = some M := by
  obtain ⟨⟨A, e, ha⟩, hv⟩ := Blocks.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A, e, includes_blocks ha⟩, hv⟩

theorem extends_interval {x : Term} {M : Mat} (h : Interval.run? x = some M) :
    segment.run? x = some M :=
  extends_blocks (Blocks.extends_interval h)

theorem not_preserves :
    ¬ ∀ a b, segment.terms.Rel b a → segment.matrices.Rel (segment.convert b) (segment.convert a) := by
  intro h
  let a : segment.terms.State := ⟨high, by rw [domain]; decide⟩
  let b : segment.terms.State := ⟨low, segment.closed a.2 Witness.source⟩
  have ha : (segment.convert a).1 = highM :=
    segment.unique (includes (.inl rfl)) (segment.convert a).2 high_val (segment.sound a)
  have hl : Interval.Inside lowM := .inr (Std2.exp 2 (.diag 1))
  have hb : (segment.convert b).1 = lowM :=
    segment.unique (includes hl) (segment.convert b).2 low_val (segment.sound b)
  have hr := rel_iff.mp (h a b (rel_iff.mpr Witness.source))
  rw [hb, ha] at hr
  exact Witness.no_step hr

def goals : TransGoals (fun _ : Unit => segment.terms) (fun _ => segment.matrices)
    (fun _ _ => True) (fun _ => segment.convert) where
  sourceEn := "extended Buchholz up to and including psi_0(Omega_omega + omega)"
  sourceJa := "拡張ブーフホルツの psi_0(W_w + w) 以下"
  targetEn := "standard BM4 matrices through (000)(111)(100)(200)"
  targetJa := "(000)(111)(100)(200) 以下の標準行列 (BM4)"
  preserves := .refuted fun h => not_preserves (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => segment.injective h
  surjective := .proved (by
    intro _ M
    obtain ⟨a, e⟩ := segment.onto M
    exact ⟨a, trivial, e⟩)
  cofinal := .proved (by
    intro _ a _ c hr
    obtain ⟨b, hb, hbc⟩ := segment.cofinal a c hr
    exact ⟨b, trivial, hb, hbc⟩)
  rank := .proved fun _ => ⟨segment.terms_wf, segment.matrices_wf, fun a _ => segment.rank a⟩

/-- Equality with the actual googology-lean source and target ranks. -/
theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (Googology.Trans.BMS.bmsAllL_wf 2) (embed (segment.convert a).1) =
      Term.val a.1.1 :=
  (bm4_rank (segment.convert a).1).symm.trans (segment.rank_val a)

/-- Membership in the image only requires a matrix comparison once standardness is known. -/
theorem inside_iff (A : trio.State) : segment.Inside A ↔ ¬ TRIO.seqlex summit A.1 := by
  have hn : top.1 ≠ [] := by change summit ≠ []; decide
  constructor
  · intro ha hl
    have hr := Interval.reach_lex A top hn hl
    exact (segment.upper ha).not_gt (segment.smaller ha hr
      (evaluate_val A.2.1 A.2.2) (evaluate_val top.2.1 top.2.2))
  · intro h
    by_cases he : A.1 = []
    · exact (reach_empty top A hn he).to_reflTransGen
    rcases TRIO.seqlex_total summit A.1 with e | hl | hl
    · rw [show A = top from Subtype.ext e.symm]; exact .refl
    · exact (h hl).elim
    · exact (Interval.reach_lex top A he hl).to_reflTransGen

theorem run_iff {x : Term} {M : Mat} : segment.run? x = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M ∧ Val M (readTerm x) := by
  rw [segment.run_iff]
  constructor
  · rintro ⟨⟨A, rfl, ha⟩, hv⟩
    exact ⟨A.2.1, A.2.2, (inside_iff A).mp ha, hv⟩
  · rintro ⟨hs, hn, hl, hv⟩
    exact ⟨⟨⟨M, hs, hn⟩, rfl, (inside_iff _).mpr hl⟩, hv⟩

section
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

def toAll (a : segment.terms.State) := embed (segment.convert a).1

theorem raw_image (M : Mat) : (∃ a, toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M := by
  constructor
  · rintro ⟨a, ha⟩
    have he : (segment.convert a).1.1 = M := toL_injective (congrArg Subtype.val ha)
    rw [← he]
    exact ⟨(segment.convert a).1.2.1, (segment.convert a).1.2.2,
      (inside_iff _).mp (segment.convert a).2⟩
  · rintro ⟨hs, hn, hl⟩
    let A : trio.State := ⟨M, hs, hn⟩
    obtain ⟨a, ha⟩ := segment.onto ⟨A, (inside_iff A).mpr hl⟩
    exact ⟨a, congrArg (fun B : segment.matrices.State => embed B.1) ha⟩

def goalsAll : TransGoals (fun _ : Unit => segment.terms) (fun _ => bmsAllL 2)
    (fun _ _ => True) (fun _ => toAll) where
  sourceEn := goals.sourceEn
  sourceJa := goals.sourceJa
  targetEn := "all three-row matrices"
  targetJa := "全ての3行行列"
  preserves := .refuted fun h => not_preserves fun a b hr =>
    rel_iff.mpr (reflect_step (h () a b trivial trivial hr))
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    apply rel_iff.mpr
    exact reflect_step ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ e => segment.injective (Subtype.ext (embed_injective e))
  surjective := .refuted (by
    intro h
    obtain ⟨a, _, he⟩ := h () (asBms SRO)
    exact embed_ne_sro (segment.convert a).1 he)
  cofinal := .proved (by
    rintro _ a _ _ ⟨hne, n, rfl⟩
    let C := trio.step (segment.convert a).1 (n+1)
    have he : embed C = (bmsAllL 2).step (toAll a) n := expand_bridge (segment.convert a).1.2.1 n
    have hs : trio.Rel C (segment.convert a).1 := reflect_step ⟨hne, n, he⟩
    obtain ⟨b, hb, hr⟩ := segment.full_cofinal a C hs
    rw [← he]
    exact ⟨b, trivial, rel_iff.mpr hb, embed_reach hr⟩)
  rank := .proved fun _ => ⟨segment.terms_wf, bmsAllL_wf 2, fun a _ =>
    (bm4_rank (segment.convert a).1).symm.trans
      ((Interval.restrict_rank bm4_wf (segment.convert a)).symm.trans (segment.rank a))⟩

end

theorem bounds (U : Cut) {A : trio.State} (ha : U.Inside A) (hne : A.1 ≠ []) : Remaining.At A.1 := by
  have hot := (U.good A ha).1
  refine ⟨hot, ?_⟩
  intro k
  have hn : evaluate A.1 ≠ z := by
    have hr : trio.Rel (trio.step A 0) A := ⟨hne, 0, rfl⟩
    exact (lt_of_le_of_lt (z_le _) ((U.good A ha).2 _ hr)).ne'
  have hf : isOT (fs (evaluate A.1) (natT k)) = true ∧
      fs (evaluate A.1) (natT k) < evaluate A.1 := by
    rcases cof_of_lt_Om1 _ hot (val_lt_Om1 (evaluate_val A.2.1 A.2.2)) hn with h | h
    · rw [fs_eq_fsD_of_cof_succ _ h (natT k) z, ← fs_eq_fsD_of_cof_succ _ h z z]
      exact fs_ot_lt hot ⟨rfl, by rw [h]⟩
    · exact fs_ot_lt hot ⟨isOT_natT k, by rw [h]; exact ⟨k, rfl⟩⟩
  obtain ⟨i, hi⟩ := U.covers A ha _ hf.1 hf.2
  let j := max i (k+2)
  have hr : trio.Rel (trio.step A j) A := ⟨hne, j, rfl⟩
  exact ⟨j, le_max_right _ _, le_trans hi (Remaining.prefix_le
    (fun _ h => U.good _ (h.to_reflTransGen.trans ha)) hr (expansion_reach A (le_max_left _ _))), (U.good A ha).2 _ hr⟩

/-- The unresolved bounds now start strictly above the summit in matrix order. -/
def Above : Prop :=
  ∀ A : trio.State, TRIO.seqlex summit A.1 → col A.1 (A.1.length-1) ≠ (0,0,0) →
    Remaining.At A.1

theorem above_iff : Above ↔ Remaining.Bounds := by
  constructor
  · intro h A hp
    by_cases hl : TRIO.seqlex summit A.1
    · exact h _ hl hp.2.2.1
    exact bounds segment ((inside_iff A).mpr hl) (List.length_pos_iff.mp (by have := hp.1; omega))
  · intro h A hl hz
    have ho : ¬ Interval.Inside A := fun hi => (inside_iff A).mp (includes hi) hl
    exact Remaining.outside_bounds h A ho hz

theorem rank_inverse_iff_above :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ Above :=
  Remaining.full_inverse_iff.trans above_iff.symm

#guard segment.run? (.psi .nil (.cons Term.tw .nil Term.tw)) == some summit
#guard segment.run? (.psi .nil (.cons Term.tw .nil (Term.numeral 3))) == some (line 3)
#guard segment.run? (.cons .nil (.cons Term.tw .nil (Term.numeral 2))
    (.psi .nil (.cons Term.tw .nil (Term.numeral 2)))) == some (line 2 ++ line 2)
#guard segment.run? (.cons .nil (.cons Term.tw .nil Term.tw) Term.t1) == none

#print axioms line_tree
#print axioms segment
#print axioms goals
#print axioms goalsAll
#print axioms raw_image
#print axioms run_iff
#print axioms rank_val
#print axioms extends_blocks
#print axioms rank_inverse_iff_above

end Ytosk.Inverse.Stack

/-
**下界のエンジン（x に依存する呼び出しの鎖に沿った帰納法）。2026-11-15。**

行列 `M`（最後の列 `x`）の値 `ρ` と、`x` より前で `M` の等式を満たす別の値 `σ`（展開 `M[n]` の値）について、
`x` に依存する呼び出し（`DepX M x`）のすべてで「はさみうち」

    o の呼び出し: `RO η (ρ.o i) (σ.o i)`   （`fsD(o, η) ≤ o' ≤ o`、単項どうし）
    v の呼び出し: `RS η (ρ.v i) (σ.v i)`   （最後の加数が `RO`、前に `[W', W)` の加数が入る）

を示す。依存の形は `OShapeD`・`VShape`（どの呼び出しも `D` の中の依存はちょうど 1 つ）で、枠は
- o の枠（最後の数える子）: `step_lb`・`step_ub`
- 添字だけの枠: `RO.sub`
- upgrade の枠: `v_upgQ`
- bump の枠: `RO.omega` を 2 回、`v_bumpQ`
葉の親の枠の上界だけは仮定 `hLeaf` に置く（新しい側に引き金が立ちうる枠。上界そのものか、新しい側に引き金がないことを渡す）。

測定: tmp/claude/lbwalk.py・depbranch.py（3 集合、道の上のすべての呼び出しで下界・上界とも例外 0）。
-/
import Ytosk.V3LBTerm

namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1 Ytosk.WfQrL2 Ytosk.WfQrL3 Ytosk.WfQrL4 Ytosk.WfQrL10

/-- The sandwich on single terms: `fsD(a, η) ≤ a' ≤ a`, with the top node of `a` not at the end of the
`fsD` path. The lower bound is strict unless `η ≠ 0` (for `η = 0` the frame lemmas need strictness). -/
def RO (η a a' : T) : Prop :=
  ∃ s y s' y', a = psi s y z ∧ a' = psi s' y' z ∧ isOT a = true ∧ isOT a' = true ∧
    isSucc y = false ∧ a ≠ one ∧ fsD a η ≤ a' ∧ a' ≤ a ∧ (η ≠ z ∨ fsD a η < a')

/-- The sandwich on sums: the last summand changes by `RO`, and summands in `[W', W)` are re-exposed. -/
def RS (η v v' : T) : Prop :=
  ∃ B Q W W', v = app B W ∧ v' = app B (app Q W') ∧ (∀ q ∈ summands Q, W' ≤ q ∧ q < W) ∧ RO η W W'

theorem RO.single {η a a' : T} (h : RO η a a') : Single a ∧ Single a' := by
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', -⟩ := h
  exact ⟨⟨ha, _, _, rfl⟩, ⟨ha', _, _, rfl⟩⟩

theorem RO.le {η a a' : T} (h : RO η a a') : a' ≤ a := by
  obtain ⟨s, y, s', y', rfl, rfl, -, -, -, -, -, hu, -⟩ := h
  exact hu

/-- `Q ++ W' ≤ W` when the summands of `Q` are below the single `W` and `W' ≤ W`. -/
theorem app_Q_le {s y : T} : ∀ {Q W' : T}, (∀ q ∈ summands Q, q < psi s y z) → W' ≤ psi s y z →
    app Q W' ≤ psi s y z
  | z, _, _, h => by simpa using h
  | psi a b c, W', hQ, _ => by
    simp only [app_psi]
    exact le_of_lt (lt_of_head_lt (by simpa [head] using hQ (psi a b z) (by simp [summands])))

/-- The head of `Q ++ W'` is at least the single `W'` when the summands of `Q` are. -/
theorem le_head_app_Q {s' y' : T} : ∀ {Q : T}, (∀ q ∈ summands Q, psi s' y' z ≤ q) →
    psi s' y' z ≤ head (app Q (psi s' y' z))
  | z, _ => by simp [head]
  | psi a b c, hQ => by
    simp only [app_psi, head]
    exact hQ (psi a b z) (by simp [summands])

theorem RS.last {η v v' : T} (h : RS η v v') : RO η (last v) (last v') := by
  obtain ⟨B, Q, W, W', rfl, rfl, -, hW⟩ := h
  have hW2 := hW
  obtain ⟨s, y, s', y', rfl, rfl, -⟩ := hW2
  rw [WfQrL12.last_app_single, ← app_assoc, WfQrL12.last_app_single]
  exact hW

theorem RS.bounds {η v v' : T} (h : RS η v v') :
    v ≠ z ∧ isSucc v = false ∧ fsD v η ≤ v' ∧ v' ≤ v ∧ (η ≠ z ∨ fsD v η < v') := by
  obtain ⟨B, Q, W, W', rfl, rfl, hQ, hW⟩ := h
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', hys, hne, hLB, hUB, hnd⟩ := hW
  refine ⟨(fun h => by have := (app_eq_z h).2; cases this), ?_, ?_, ?_, ?_⟩
  · rw [isSucc_app B (by simp)]; exact isSucc_psi_nz hne
  · rw [fsD_app B (by simp)]
    exact app_le_app_left B (le_trans hLB (WfQrH6.le_app_Q (fun q hq => (hQ q hq).1)))
  · exact app_le_app_left B (app_Q_le (fun q hq => (hQ q hq).2) hUB)
  · rcases hnd with h | h
    · exact Or.inl h
    · right
      rw [fsD_app B (by simp)]
      exact app_lt_app_left B (lt_of_lt_of_le h (WfQrH6.le_app_Q (fun q hq => (hQ q hq).1)))

/-- The subscript frame `o = ψ_v(0)`. -/
theorem RO.sub {η v v' : T} (h : RS η v v') (hot : isOT (psi v z z) = true)
    (hot' : isOT (psi v' z z) = true) : RO η (psi v z z) (psi v' z z) := by
  obtain ⟨hvz, hvs, hl, hu, hnd⟩ := h.bounds
  refine ⟨v, z, v', z, rfl, rfl, hot, hot', rfl, ?_, ?_, ?_, ?_⟩
  · intro h1; unfold one at h1
    obtain ⟨h2, -, -⟩ := T.psi.inj h1
    exact hvz h2
  · rw [fsD_sub hvz hvs, psi_z_le_iff]
    rcases (le_iff _ _).mp hl with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, le_refl _⟩
  · rw [psi_z_le_iff]
    rcases (le_iff _ _).mp hu with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, le_refl _⟩
  · rcases hnd with h | h
    · exact Or.inl h
    · right
      rw [fsD_sub hvz hvs, psi_lt_psi_z_iff]; exact Or.inl h

/-- The `o` frame at the last counted child; the upper bound of the new argument is given. -/
theorem RO.frame {η v pre a a' : T} (hpre : isOT pre = true) (h : RO η a a')
    (hot : isOT (psi v (spArg v pre a) z) = true) (hot' : isOT (psi v (spArg v pre a') z) = true)
    (hub : spArg v pre a' ≤ spArg v pre a) :
    RO η (psi v (spArg v pre a) z) (psi v (spArg v pre a') z) := by
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', hys, hne, hLB, hUB, hnd⟩ := h
  simp only [WfQrL4.spArg_single] at hot hot' hub ⊢
  have hlb : fsD (step v pre s y z) η ≤ step v pre s' y' z ∧
      (η ≠ z ∨ fsD (step v pre s y z) η < step v pre s' y' z) := by
    rcases hnd with hη | hs
    · exact ⟨step_lb hη hpre ha ha' hys hLB hUB, Or.inl hη⟩
    · have := step_lb_strict (v := v) hpre ha ha' hys hs hUB
      exact ⟨le_of_lt this, Or.inr this⟩
  refine ⟨v, _, v, _, rfl, rfl, hot, hot', step_not_succ ha hys hne, ?_, ?_, ?_, ?_⟩
  · intro h1; unfold one at h1
    obtain ⟨-, h2, -⟩ := T.psi.inj h1
    exact step_ne_z ha h2
  · rw [fsD_psi (step_ne_z ha) (step_not_succ ha hys hne), psi_z_le_iff]
    exact Or.inr ⟨rfl, hlb.1⟩
  · rw [psi_z_le_iff]; exact Or.inr ⟨rfl, hub⟩
  · rcases hlb.2 with h | h
    · exact Or.inl h
    · right
      rw [fsD_psi (step_ne_z ha) (step_not_succ ha hys hne), psi_lt_psi_z_iff]
      exact Or.inr ⟨rfl, h⟩

/-- The upper bound of the new argument at an `o` frame whose child keeps a zero argument. -/
theorem RO.arg_ub {η v pre a a' : T} (h : RO η a a')
    (hz : ∀ s, a = psi s z z → ∃ s', a' = psi s' z z) : spArg v pre a' ≤ spArg v pre a := by
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', hys, hne, hLB, hUB, -⟩ := h
  simp only [WfQrL4.spArg_single]
  apply step_ub ha ha' hys hLB hUB
  intro hy0
  subst hy0
  obtain ⟨s'', hs''⟩ := hz s rfl
  obtain ⟨-, hy', -⟩ := T.psi.inj hs''
  subst hy'
  intro hT; exact T.not_lt_z _ hT.1

/-- The upper bound of the new argument at an `o` frame where the new value does not trigger. -/
theorem RO.arg_ub_notrig {η v pre a a' : T} (h : RO η a a')
    (hnt : ∀ s' y', a' = psi s' y' z → ¬ Trig v pre s' y') : spArg v pre a' ≤ spArg v pre a := by
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', hys, hne, hLB, hUB, -⟩ := h
  simp only [WfQrL4.spArg_single]
  exact step_ub ha ha' hys hLB hUB (fun _ => hnt s' y' rfl)

/-- One `ω` layer. -/
theorem RO.omega {η S a a' : T} (hS : isOT S = true) (h : RO η a a') :
    RO η (omega (add S a)) (omega (add S a')) := by
  obtain ⟨s, y, s', y', rfl, rfl, ha, ha', hys, hne, hLB, hUB, hnd⟩ := h
  obtain ⟨B, Q, hB, hB', hQ⟩ := add_exchangeQ hS ⟨ha', _, _, rfl⟩ hUB
  have hX : isOT (add S (psi s y z)) = true := isOT_add hS ha
  have hX' : isOT (add S (psi s' y' z)) = true := isOT_add hS ha'
  have hXz : add S (psi s y z) ≠ z := by
    rw [hB]; intro h; have := (app_eq_z h).2; cases this
  obtain ⟨σ, β, hσ, hβ⟩ := omega_arg_not_succ (by rw [← hB]; exact hX) hys hne
  obtain ⟨σ', β', hσ'⟩ := omega_psi_form (add S (psi s' y' z))
  have hRu : app Q (psi s' y' z) ≤ psi s y z := app_Q_le (fun q hq => (hQ q hq).2) hUB
  have hlb : fsD (Ytosk.omega (add S (psi s y z))) η ≤ Ytosk.omega (add S (psi s' y' z)) ∧
      (η ≠ z ∨ fsD (Ytosk.omega (add S (psi s y z))) η < Ytosk.omega (add S (psi s' y' z))) := by
    rw [hB, hB']
    rcases hnd with hη | hs
    · exact ⟨omega_lb hη hys hne (by rw [← hB]; exact hX) (by rw [← hB']; exact hX')
        (le_trans hLB (WfQrH6.le_app_Q (fun q hq => (hQ q hq).1))) hRu, Or.inl hη⟩
    · have := omega_lb_strict (η := η) hys hne (by rw [← hB]; exact hX) (by rw [← hB']; exact hX')
        (lt_of_lt_of_le hs (le_head_app_Q (fun q hq => (hQ q hq).1))) hRu
      exact ⟨le_of_lt this, Or.inr this⟩
  exact ⟨σ, β, σ', β', by rw [hB]; exact hσ, hσ', isOT_omega hX, isOT_omega hX', hβ,
    omega_ne_one hXz, hlb.1, omega_le_omegaO hX' hX (add_le_add_left S hUB), hlb.2⟩

/-- The bump term with the value `oK` at the last child, as two `ω` layers. -/
theorem bumpWQ_eq {M : Mat} {ρ : Valn} {i : Nat} {L K : List Nat} {oK : T}
    (hK : ∀ d ∈ K, isOT (ρ.o d) = true) (hok : isOT oK = true)
    (hL : ∀ d ∈ L, isOT (bumpTerm M ρ i d) = true) :
    bumpWQ M ρ i L K oK =
      omega (add (sumN (one :: L.map (bumpTerm M ρ i))) (omega (add (sumN (K.map ρ.o)) oK))) := by
  have hK0 : isOT (sumN (K.map ρ.o)) = true := isOT_sumN _ (fun t ht => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hK d hd)
  have hP0 : isOT (sumN (one :: L.map (bumpTerm M ρ i))) = true := isOT_sumN _ (fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hL d hd)
  unfold bumpWQ
  rw [sumN_snoc, sf_ot (isOT_add hK0 hok), ← List.cons_append, sumN_snoc,
    sf_ot (isOT_add hP0 (isOT_omega (isOT_add hK0 hok)))]

theorem bumpW_eq_bumpWQ {M : Mat} {ρ : Valn} {i j k : Nat} {L K : List Nat}
    (hch : children M i = L ++ [j]) (hjb : col M j = bump M i) (hchj : children M j = K ++ [k]) :
    bumpW M ρ i = bumpWQ M ρ i L K (ρ.o k) := by
  have hj : bumpTerm M ρ i j = omega (sumN (K.map ρ.o ++ [ρ.o k])) := by
    unfold bumpTerm; rw [if_pos hjb, hchj, List.map_append, List.map_singleton]
  unfold bumpW bumpWQ
  rw [hch, List.map_append, List.map_singleton, hj]

/-- The relation carried by the engine. At an `o` call below `x`, a zero argument stays zero. -/
def EngLB (η : T) (ρ σ : Valn) (x : Nat) (b : Bool) (i : Nat) : Prop :=
  match b with
  | true => RO η (ρ.o i) (σ.o i) ∧
      (i < x → ∀ s, ρ.o i = psi s z z → ∃ s', σ.o i = psi s' z z)
  | false => RS η (ρ.v i) (σ.v i)

section
variable {M : Mat} {x : Nat} {ρ ρN σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The lower-bound engine.** -/
theorem lb_engine (hC : Cons M ρ) (hG : Good3 M ρ) (hx : x + 1 = M.length) (hRM : Rk M rkM)
    (hxN : ρN.o x = σ.o x)
    (hEo : ∀ i, i < x → DepX M x true i → oRhs M (glueQ M x ρ ρN σ.o σ.v) i = σ.o i)
    (hEv : ∀ i, i < x → DepX M x false i → vRhs M (glueQ M x ρ ρN σ.o σ.v) i = σ.v i)
    (hX : RO η (ρ.o x) (σ.o x))
    (hOS : ∀ i, i < x → DepX M x true i → OShapeD M x i)
    (hVS : ∀ i, i < x → DepX M x false i → VShape M x i)
    (hSo : ∀ c, c ≤ x → DepX M x true c → Single (σ.o c))
    (hSv : ∀ i, i < x → DepX M x false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L R, i < x → DepX M x true i → ¬ DepX M x false i → children M i = L ++ x :: R →
      σ.o i ≤ ρ.o i ∨ ∀ s' y', σ.o x = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') :
    ∀ n b i, rkM b i < n → (i < x ∨ (b = true ∧ i = x)) → DepX M x b i → EngLB η ρ σ x b i := by
  intro n
  induction n with
  | zero => intro b i h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro b i hrk hix hd
    rcases hix with hi | ⟨rfl, rfl⟩
    swap
    · exact ⟨hX, fun h => absurd h (Nat.lt_irrefl _)⟩
    have hiM : i < M.length := by omega
    obtain ⟨hrv, hrc, hr1⟩ := hRM i hiM
    cases b with
    | true =>
      show RO η (ρ.o i) (σ.o i) ∧ (i < x → ∀ s, ρ.o i = psi s z z → ∃ s', σ.o i = psi s' z z)
      rcases hOS i hi hd with ⟨hv, hnc⟩ | ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd, hcd⟩
      · -- subscript only
        have hrs : RS η (ρ.v i) (σ.v i) := ih false i (by omega) (Or.inl hi) hv
        have e1 : σ.o i = psi (σ.v i) z z := by
          rw [← hEo i hi hd, oRhs_sub hnc, glueQ_v_dep hi hv, sf_ot (WfQrL10.isOT_om (hSv i hi hv))]
        have e2 : ρ.o i = psi (ρ.v i) z z := by
          rw [(hC i hiM).1, oRhs_sub hnc, sf_ot (WfQrL10.isOT_om (hG.ot_v i hiM))]
        refine ⟨?_, fun _ _ _ => ⟨_, e1⟩⟩
        rw [e1, e2]
        exact RO.sub hrs (WfQrL10.isOT_om (hG.ot_v i hiM)) (WfQrL10.isOT_om (hSv i hi hv))
      · -- the last counted child
        have hc : c ∈ children M i := by rw [hch]; simp
        have hcM := (mem_children hc).2
        have hic := (mem_children hc).1
        have hcx : c ≤ x := by omega
        obtain ⟨hro, hzero⟩ : EngLB η ρ σ x true c :=
          ih true c (by have := hrc c hc hcb hcu; omega)
            (by rcases Nat.lt_or_ge c x with h | h; exact Or.inl h; exact Or.inr ⟨rfl, by omega⟩) hcd
        have hcS := hSo c hcx hcd
        have hle : σ.o c ≤ ρ.o c := hro.le
        have hsplit := cvals_split hch hcb hcu hR (single_ne_z (single_o hC hG hcM))
        have hdec := hG.dec i hiM
        rw [hsplit] at hdec
        have hp' : (nzs (L.map (cnt M ρ i)) ++ [σ.o c]).Pairwise (fun a b => b ≤ a) := by
          rw [List.pairwise_append] at hdec ⊢
          refine ⟨hdec.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          exact le_trans hle (hdec.2.2 a ha _ (List.mem_singleton_self _))
        have e1 : σ.o i = psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (σ.o c)) z := by
          rw [← hEo i hi hd]
          apply oRhs_frame_gen hiM hch hcb hcu hR (glueQ_v_lt hi hv) ?_ (glueQ_o_D hxN hcx hcd)
            (hG.ot_v i hiM) ?_ hcS hp'
          · intro d hd'
            by_cases hcd' : Counted M i d
            · have hdc : d < c := by
                have hsort := children_sorted M i
                rw [hch] at hsort
                exact (List.pairwise_append.mp hsort).2.2 d hd' c List.mem_cons_self
              rw [cnt_cnt _ hcd'.1 hcd'.2, cnt_cnt _ hcd'.1 hcd'.2]
              exact glueQ_o_lt (by omega) (hLnd d hd' hcd')
            · have : col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) := by
                by_cases h1 : col M d = bump M i
                · exact Or.inl h1
                · right; by_contra h2; exact hcd' ⟨h1, h2⟩
              rw [cnt_unc _ this, cnt_unc _ this]
          · intro t ht
            exact cnt_single hC hG i t (by rw [hch, List.map_append]; exact List.mem_append_left _ ht)
        have e2 : ρ.o i = psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (ρ.o c)) z :=
          o_frame_eq hC hG hiM hch hcb hcu hR
        have hpre : isOT (preState M ρ i L) = true :=
          V3Main.preState_ot_of_good hG (fun d hdL => by
            have hdM : d ∈ children M i := by rw [hch]; simp [hdL]
            exact (mem_children hdM).2)
        have hoti : isOT (psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (ρ.o c)) z) = true := by
          rw [← e2]; exact hG.ot_o i hiM
        have hoti' : isOT (psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (σ.o c)) z) = true := by
          rw [← e1]; exact (hSo i (by omega) hd).1
        have hub : spArg (ρ.v i) (preState M ρ i L) (σ.o c) ≤
            spArg (ρ.v i) (preState M ρ i L) (ρ.o c) := by
          rcases Nat.lt_or_ge c x with hcx' | hcx'
          · exact hro.arg_ub (hzero hcx')
          · have hcxe : c = x := by omega
            subst hcxe
            rcases hLeaf i L R hi hd hv hch with h | h
            · rw [e1, e2] at h
              rcases psi_z_le_iff.mp h with h | ⟨_, h⟩
              · exact absurd h (lt_irrefl _)
              · exact h
            · exact hro.arg_ub_notrig h
        refine ⟨?_, ?_⟩
        · rw [e1, e2]
          exact RO.frame hpre hro hoti hoti' hub
        · intro _ s hsy
          exfalso
          rw [e2] at hsy
          obtain ⟨-, h2, -⟩ := T.psi.inj hsy
          obtain ⟨s0, y0, s0', y0', hs0, -, ha0, -⟩ := hro
          rw [hs0, WfQrL4.spArg_single] at h2
          rw [hs0] at ha0
          exact step_ne_z ha0 h2
    | false =>
      show RS η (ρ.v i) (σ.v i)
      obtain ⟨h1, hpd, hcase⟩ := hVS i hi hd
      rcases hcase with ⟨h2, hu, hk, hkd⟩ | ⟨h2, L, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
      · -- upgrade frame
        have hrs : RS η (ρ.v (i + 1)) (σ.v (i + 1)) :=
          ih false (i + 1) (by have := (hr1 h1).2.1 h2 (i + 1) hu; omega) (Or.inl hk) hkd
        have hlast := hrs.last
        obtain ⟨hV, hV'⟩ := hlast.single
        have ek : (glueQ M x ρ ρ (fun _ => z) σ.v).v (i + 1) = σ.v (i + 1) := glueQ_v_dep hk hkd
        obtain ⟨B, Q, hB, hB', hQ⟩ := v_upgQ (σ := glueQ M x ρ ρ (fun _ => z) σ.v) hC hiM h1 h2 hu
          (vOpt_glueQ hi hpd) (vOpt_ot hG hiM) hV (by rw [ek]; exact hV') (by rw [ek]; exact hlast.le)
        rw [ek] at hB' hQ
        have e : σ.v i = sf (add (vOpt ρ (par M 1 i)) (last (σ.v (i + 1)))) := by
          rw [← hEv i hi hd]
          unfold vRhs
          rw [if_neg h1, if_pos h2, hu, vOpt_glueQ hi hpd]
          simp only
          rw [glueQ_v_dep hk hkd]
        have e' : vRhs M (glueQ M x ρ ρ (fun _ => z) σ.v) i =
            sf (add (vOpt ρ (par M 1 i)) (last (σ.v (i + 1)))) := by
          unfold vRhs
          rw [if_neg h1, if_pos h2, hu, vOpt_glueQ hi hpd]
          simp only
          rw [ek]
        exact ⟨B, Q, _, _, hB, by rw [e, ← e', hB'], hQ, hlast⟩
      · -- bump frame
        have hj : j ∈ children M i := by rw [hch]; simp
        have hk : k ∈ children M j := by rw [hchj]; simp
        have hjM := (mem_children hj).2
        have hkM := (mem_children hk).2
        have hkx : k ≤ x := by omega
        obtain ⟨hro, -⟩ : EngLB η ρ σ x true k :=
          ih true k (by have := (hr1 h1).2.2 h2 j hj hjb k hk; omega)
            (by rcases Nat.lt_or_ge k x with h | h; exact Or.inl h; exact Or.inr ⟨rfl, by omega⟩) hkd
        obtain ⟨hkS, hkS'⟩ := hro.single
        have hKot : ∀ d ∈ K, isOT (ρ.o d) = true := fun d hdK => by
          have hdM : d ∈ children M j := by rw [hchj]; simp [hdK]
          exact hG.ot_o d (mem_children hdM).2
        have hLot : ∀ d ∈ L, isOT (bumpTerm M ρ i d) = true := fun d _ => by
          unfold bumpTerm
          split
          · exact isOT_omega (isOT_sumN _ (fun t ht => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
              exact hG.ot_o e (mem_children he).2))
          · rfl
        have hK0 : isOT (sumN (K.map ρ.o)) = true := isOT_sumN _ (fun t ht => by
          obtain ⟨d, hd', rfl⟩ := List.mem_map.mp ht; exact hKot d hd')
        have hP0 : isOT (sumN (one :: L.map (bumpTerm M ρ i))) = true := isOT_sumN _ (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · rfl
          · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp ht; exact hLot d hd')
        have hWW : RO η (bumpW M ρ i) (bumpWQ M ρ i L K (σ.o k)) := by
          rw [bumpW_eq_bumpWQ hch hjb hchj, bumpWQ_eq hKot hkS.1 hLot, bumpWQ_eq hKot hkS'.1 hLot]
          exact RO.omega hP0 (RO.omega hK0 hro)
        obtain ⟨hW, hW'⟩ := hWW.single
        have eg := bumpW_glueQ (ρ := ρ) (ρN := ρN) (oq := σ.o) (vq := fun _ => z) hx hxN hch hjb hchj hkd
          hKnd hLnd
        obtain ⟨B, Q, hB, hB', hQ⟩ := v_bumpQ (σ := glueQ M x ρ ρN σ.o (fun _ => z)) hC hiM h1 h2
          (vOpt_glueQ hi hpd) (vOpt_ot hG hiM) hW (by rw [eg]; exact hW') (by rw [eg]; exact hWW.le)
        rw [eg] at hB' hQ
        have e : σ.v i = sf (add (vOpt ρ (par M 1 i)) (bumpWQ M ρ i L K (σ.o k))) := by
          rw [← hEv i hi hd]
          unfold vRhs
          rw [if_neg h1, if_neg h2, vOpt_glueQ hi hpd]
          have e1 : omega (sumN (one :: (children M i).map (bumpTerm M (glueQ M x ρ ρN σ.o σ.v) i))) =
              bumpW M (glueQ M x ρ ρN σ.o σ.v) i := rfl
          rw [e1, bumpW_glueQ hx hxN hch hjb hchj hkd hKnd hLnd]
        have e' : vRhs M (glueQ M x ρ ρN σ.o (fun _ => z)) i =
            sf (add (vOpt ρ (par M 1 i)) (bumpWQ M ρ i L K (σ.o k))) := by
          unfold vRhs
          rw [if_neg h1, if_neg h2, vOpt_glueQ hi hpd]
          have e2 : omega (sumN (one :: (children M i).map
              (bumpTerm M (glueQ M x ρ ρN σ.o (fun _ => z)) i))) =
              bumpW M (glueQ M x ρ ρN σ.o (fun _ => z)) i := rfl
          rw [e2, eg]
        exact ⟨B, Q, _, _, hB, by rw [e, ← e', hB'], hQ, hWW⟩

end

end Ytosk.LB

#print axioms Ytosk.LB.lb_engine

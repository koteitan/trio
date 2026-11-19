import Ytosk.V3C1BumpLink

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

def LastKidComps (N : Mat) (τ : Valn) : Prop :=
  ∀ a b, b ∈ children N a → (∀ d ∈ children N a, d ≤ b) → col N b ≠ bump N a →
    ∀ u, ¬ τ.v a < u → ∀ g ∈ comps u (τ.o b), g ∈ comps u (τ.o a)

def HLastKid : Prop :=
  ∀ N σ, Std N → Cons N σ → Good3 N σ → LastKidComps N σ

def C1UntopEnd (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      Anc0 (M.take (r + L)) c0 (q - 1)

/-- The child toward the subtree endpoint is the last child. -/
theorem c1_last_on_path {N : Mat} {a k : Nat} (he : EndAt N a k)
    (hne : a ≠ k) (hk : k < N.length) :
    ∃ b ∈ children N a, Anc0 N b k ∧ ∀ d ∈ children N a, d ≤ b := by
  have hak : Anc0 N a k := he.2.1 _ he.1 le_rfl
  obtain ⟨b, hb, hbk⟩ := child_toward hak hne hk
  refine ⟨b, hb, hbk, ?_⟩
  intro d hd
  by_contra hn
  have hdk := c1_desc_le_end he (anc0_of_child hd)
  exact not_anc_sib hb hd (by omega) (anc_between hbk d (by omega) hdk)

/-- Components of the omega part of qnS propagate up every column of the row-0 path. -/
theorem c1_path_comps {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hLK : HLastKid) (hE : C1UntopEnd M) :
    ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ∀ u, ¬ lt (ρ.v r) u = true →
    ∀ g ∈ comps u (omega (sumN (one ::
      ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))),
    ∀ a, Anc0 (M.take (r + L)) c0 a → Anc0 (M.take (r + L)) a (q - 1) →
      g ∈ comps u (τ.o a) := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u hu g hgW a hca hak
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  have hEnd := hE r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  obtain ⟨hpq, hnqT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqT : q ∈ children (M.take (r + L)) r := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hpq⟩, by simpa using hqx⟩
  have hcq : c0 ≠ q := by
    intro he
    subst c0
    exact hnqT (by simpa [CL] using (List.mem_filter.mp hcCL).2)
  have he0 : EndAt (M.take (r + L)) c0 (q - 1) := by
    refine ⟨hEnd.le, fun t hct htk => anc_between hEnd t hct htk, ?_⟩
    rw [show q - 1 + 1 = q by have := (mem_children hqT).1; omega]
    exact not_anc_sib hcT hqT hcq
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  have hux : ∀ d, upg M (r + L - 1) = some d → d = r + L := by
    intro d hd
    rw [hun] at hd
    cases hd
  have hvk : τ.v (q - 1) = qnS M ρ r L q := by
    rw [v_upg_takeG I hlen hτ hG hux hup hqx]
    exact c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
  have hk2 : entry (M.take (r + L)) 2 (q - 1) ≠ 1 := by
    rw [entry_take M 2 hkx]
    exact (upg_e12 hup).2
  have hStdT : Std (M.take (r + L)) := std_take hM (r + L) (by omega)
  have hLast := hLK (M.take (r + L)) τ hStdT hτ hG
  have hgk : g ∈ comps u (τ.o (q - 1)) := by
    have hgv : g ∈ comps u (τ.v (q - 1)) := by
      rw [hvk]
      exact c1_comps_add_right u hgW (ρ.v r)
    rw [o_cl_eq hτ hG hkT]
    apply comps_psi_mem_of
      (not_lt.mpr (by rw [hvk]; exact le_trans (not_lt.mp hu) (le_of_lt (qnS_gt M ρ r L q))))
    exact Or.inr (Or.inr (Or.inl hgv))
  have key : ∀ n a, q - 1 - a = n → Anc0 (M.take (r + L)) c0 a →
      Anc0 (M.take (r + L)) a (q - 1) → g ∈ comps u (τ.o a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hna hca hak
      by_cases heq : a = q - 1
      · rwa [heq]
      have haT : a < (M.take (r + L)).length := Nat.lt_of_le_of_lt hak.le hkT
      have haEnd : EndAt (M.take (r + L)) a (q - 1) := by
        refine ⟨hak.le, fun t hat htk => anc_between hak t hat htk, ?_⟩
        intro h
        exact he0.2.2 (hca.trans h)
      obtain ⟨b, hb, hbk, hbl⟩ := c1_last_on_path haEnd heq hkT
      have hab : a < b := (mem_children hb).1
      have hcb : Anc0 (M.take (r + L)) c0 b := hca.trans (anc0_of_child hb)
      have hbound : ¬ τ.v a < u := c1_path_v_bound hM hS I Ctx hlen hr hq hqr hncl hτ hCL hca hak hu
      by_cases hbb : col (M.take (r + L)) b = bump (M.take (r + L)) a
      · have hbne : b ≠ q - 1 := by
          intro hbq
          have he2b := congrArg (fun t : Nat × Nat × Nat => t.2.2) hbb
          change entry (M.take (r + L)) 2 b = 1 at he2b
          rw [hbq] at he2b
          exact hk2 he2b
        have hbEnd : EndAt (M.take (r + L)) b (q - 1) := by
          refine ⟨hbk.le, fun t hbt htk => anc_between hbk t hbt htk, ?_⟩
          intro h
          exact he0.2.2 (hcb.trans h)
        obtain ⟨c, hc, hck, hcl⟩ := c1_last_on_path hbEnd hbne hkT
        have hbc : b < c := (mem_children hc).1
        have hcc : Anc0 (M.take (r + L)) c0 c := hcb.trans (anc0_of_child hc)
        have hgc := ih (q - 1 - c) (by have := hck.le; omega) c rfl hcc hck
        have hax : a < r + L := by rw [hTlen] at haT; exact haT
        have hbx : b < r + L := by have := hbk.le; omega
        have hbM : b ∈ children M a := by
          rw [children_take] at hb
          exact (List.mem_filter.mp hb).1
        have hbbM : col M b = bump M a := by
          rwa [col_take M hbx, bump_take M hax] at hbb
        have he2a : entry M 2 a = 1 := I.be a b hbM hbbM
        have ha2 : entry (M.take (r + L)) 2 a ≠ 0 := by
          rw [entry_take M 2 hax, he2a]
          decide
        have ha1 : entry (M.take (r + L)) 1 a ≠ 0 := by
          rw [entry_take M 1 hax]
          intro h0
          have := I.r12 a h0
          omega
        exact bump_link_comps hτ hG ha1 ha2 hb hbb hbl hc hcl hbound hgc
      · have hgb := ih (q - 1 - b) (by have := hbk.le; omega) b rfl hcb hbk
        exact hLast a b hb hbl hbb u hbound g hgb
  exact key (q - 1 - a) a rfl hca hak

end Ytosk.ACpF

#print axioms Ytosk.ACpF.c1_path_comps

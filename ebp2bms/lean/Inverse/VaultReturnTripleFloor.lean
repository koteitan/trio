import Inverse.VaultReturnTripleCopy

/-! # A lower bound for the index passed through a high leaf -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L B P : List T} {w : T}

theorem Triple.floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w)
    (f : Triple M c) (hc : c ∈ children M i) (mid : entry M 1 c = entry M 1 i+1)
    (ck : c < k) (ru : rk false (c+2) < rk true i) (gt : (valuation M).v i < (valuation M).v (c+2)) :
    c+3 ≤ k ∧ (valuation M).v a ≤ (valuation M).v (c+2) := by
  have hk := cl_mem_children last.child
  have hi := (mem_children hc).1.trans (mem_children hc).2
  have hl := f.size
  have := (mem_children hc).1
  have lt : c+2 < k := by
    by_contra! hle
    exact not_anc_sib hc hk ck.ne
      (anc_between ((anc0_of_child f.bumpChild).trans (anc0_of_child f.grand)) k ck.le hle)
  refine ⟨lt,?_⟩
  have rk' := (h.rank _ (mem_children hk).2).1.trans (rank_at_child h last.child)
  have heart := last.heart
  rcases last.place with rfl|⟨ha,lev,top⟩
  · have := heart.mid
    rw [raised_one H h hk ((h.rank _ hi).1.trans hr) heart.bottom (by omega),
      add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans hr))]
    exact succ_le_of_lt gt
  have path := anc_between (anc0_of_child hk) (c+3) (by omega) lt
  have high : entry M 1 i < entry M 1 k := by have := heart.mid;omega
  have kl := (mem_children hk).2
  have child := f.next H.std hc path (by omega)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have same := t_child_col X (mem_children_iff.mp hk).2 kl top high child lt
  have := X.r1s _ _ (mem_children_iff.mp hk).2
  have jump := f.jump H.std hc heart.zero (by omega) child
    ((e1_of_col same).trans (show entry M 1 k = entry M 1 c by omega)) ((e2_of_col same).trans top)
  have zero := (f.leaf H.std).1
  have := f.mid
  have rj := (((h.rank _ hl).2.2 (by omega)).2.1 zero _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) zero jump,last.value]
  rcases lt_or_eq_of_le (show c+3 ≤ k from lt) with l|eq
  · have ready : Ready M (valuation M) rk i :=
      ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
    exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
      (fun _ hx sm => hh _ hx (sm.trans hr)) child hk l high top rj rk'
  rw [eq]




variable {V U D E F G : T}

/-- Strip one pair of corresponding high branches from the comparison. -/
theorem strip_triple (vb : isOT D = true) (vu : isOT U = true)
    (ve : isOT E = true) (vf : isOT F = true)
    (le : V ≤ D) (lt : D < U) (abs : Absorbs V U)
    (above : D < E) (bound : U ≤ G) (high : U < add V (Om F))
    (low : add D (Om G) < add V (Om F))
    (big : add V (Om F) ≤ shf D U (add D (Om E))) :
    G < F ∧ U < F ∧ F ≤ shf D U E := by
  have gf : G < F := by
    by_contra! ge
    apply low.not_ge
    refine (add_le_add_right _ vb (isOT_psi_zz vf) le).trans (add_le_add_left _ ?_)
    rcases ge.eq_or_lt with e|sm
    · rw [e];exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inl sm)).le
  have uf := bound.trans_lt gf
  have pos := (z_le _).trans_lt uf
  have om : omega (Om F) = Om F := omega_psi_zz pos.ne' (isOT_psi_zz vf)
  have fix := abs (Om F) (isOT_psi_zz vf) (by rwa [om])
  rw [om] at fix
  rw [← fix,shf_add vb vu lt vb (show isOT (Om E) = true from isOT_psi_zz ve) le_rfl,shf_self] at big
  unfold Om at big
  rw [sh_psi_gt above,sh_z] at big
  exact ⟨gf,uf,le_of_not_gt (fun h => big.not_gt
    (add_lt_add_left _ (psi_lt_psi_z_iff.mpr (.inl h))))⟩

#print axioms strip_triple
#print axioms Triple.floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

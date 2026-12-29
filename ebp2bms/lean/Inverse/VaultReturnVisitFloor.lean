import Inverse.VaultReturnDeepOrigin

/-! # Compare subscripts repeatedly along a prefix of triples -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L B P : List T} {w : T}

theorem Triple.visit_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : Visit M rk i k a q L P w)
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
  rcases last.next with ⟨_,_,eq⟩|⟨_,heart⟩
  · exact eq.trans_le gt.le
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





structure BoundIndex (V U D E : T) : Prop where
  above : U < E
  le : D ≤ E
  fixed : D = E → shf V U E = E

theorem BoundIndex.strip {V W U D E : T}
    (v : isOT V = true) (w' : isOT W = true) (u : isOT U = true)
    (e : isOT E = true)
    (le : V ≤ W) (le' : W ≤ U) (ab : Absorbs V U)
    (pos : V < E) (lo : U ≤ D)
    (cmp : BoundIndex V U (add W (Om D)) (add V (Om E))) :
    BoundIndex V U D E := by
  have small : D ≤ E := by
    by_contra! h
    have h' : Om E < Om D := psi_lt_psi_z_iff.mpr (.inl h)
    exact cmp.le.not_gt ((add_le_add_right _ w' (isOT_psi_zz e) le).trans_lt (add_lt_add_left _ h'))
  have fix (eq : D = E) : shf V U E = E := by
    rcases (le.trans le').lt_or_eq with lt|same
    case inr =>
      subst U
      exact same_shf v e pos.le
    subst D
    have om : omega (Om E) = Om E := omega_psi_zz ((z_le _).trans_lt pos).ne' (isOT_psi_zz e)
    have abs := ab (Om E) (isOT_psi_zz e) (by rw [om];exact cmp.above)
    rw [om] at abs
    have tied := cmp.fixed (cmp.le.antisymm (add_le_add_right _ w' (isOT_psi_zz e) le))
    rw [shf_add v u lt v (show isOT (Om E) = true from isOT_psi_zz e) le_rfl,shf_self,← abs] at tied
    unfold Om at tied
    rw [sh_psi_gt pos,sh_z] at tied
    rcases lt_trichotomy (shf V U E) E with l|same|g
    · exact ((add_lt_add_left U (psi_lt_psi_z_iff.mpr (.inl l) :
        psi (shf V U E) z z < psi E z z)).ne tied).elim
    · exact same
    exact ((add_lt_add_left U (psi_lt_psi_z_iff.mpr (.inl g) :
      psi E z z < psi (shf V U E) z z)).ne tied.symm).elim
  refine ⟨?_,small,fix⟩
  rcases (lo.trans small).lt_or_eq with l|eq
  · exact l
  have same := fix (small.antisymm (eq.ge.trans lo))
  have lt := shf_lt_shf v u (le.trans le') v e le_rfl pos
  rw [shf_self,same] at lt
  exact lt


#print axioms Triple.visit_floor
#print axioms BoundIndex.strip
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.WoodCut

/-! # Atomic matrices in an interval of nested psi_1 terms -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree)
open Principal (standard)
open BMRank (rank)
variable {P A L M : Mat} {x y b : T} {d : Nat} {F : T → T} {D E : trio.State}

def Covered (P : Mat) (b : T) (D : trio.State) :=
  ∀ E : trio.State, Atomic E.1 → rank E < rank D →
    ∃ B : trio.State, rank E ≤ rank B ∧ rank B < rank D ∧
      ∃ v, Represents P b B.1 v ∧ isOT v = true

theorem cover_fs (s : Graft.Seed P b) (he : Snoc.arg P = b) (ht : Tree D.1 y)
    (hc : cof y = .omega)
    (hf : ∀ i, ∃ B : trio.State, Represents P b B.1 (fs y (natT i))) :
    Covered P b D := by
  intro E _ hl
  have hv := ht.path D rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen
  obtain ⟨i,hi⟩ := fs_cof_omega _ ht.data.2.2.ot hc _ hv.data.2.2.ot ((tree_lt hv ht).mp hl)
  obtain ⟨B,hB⟩ := hf i
  have ho := fs_ot_lt ht.data.2.2.ot ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  have hh := resolve s he hB ho.1
  exact ⟨B,((tree_lt hv hh).mpr hi).le,(tree_lt hh ht).mpr ho.2,_,hB,ho.1⟩

theorem cover_diagonal (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Hole P b A d F) (hd : D.1 = cap A d) (ht : Tree D.1 (F (Om one))) :
    Covered P b D := by
  have hs : standard (cap A d) := hd ▸ D.2
  apply cover_fs s he ht (h.diagonal 0).1
  intro i
  have hx : evaluate (expand D.1 i) = F^[i] z := by
    induction i with
    | zero => rw [hd,h.expand_cap s.atomic hs]; rfl
    | succ i ih =>
      have hv := (ht.child (by rw [hd];simp [cap]) i).1
      rw [ih] at hv
      have hr : Represents P b (trio.step D (i+1)).1 (F^[i+1] z) := by
        change Represents P b (expand D.1 _) _
        rw [hd,h.cap_step s.atomic hs,← hd,Function.iterate_succ_apply']
        exact h.fill (.ground hv)
      exact (resolve s he hr (by
        rw [← (h.diagonal i).2]
        exact (fs_ot_lt ht.data.2.2.ot ⟨isOT_natT i,by rw [(h.diagonal i).1]; exact ⟨i,rfl⟩⟩).1)).eval
  have hv := (ht.child (by rw [hd];simp [cap]) i).1
  rw [hx] at hv
  refine ⟨trio.step D (i+1),?_⟩
  change Represents P b (expand D.1 _) _
  rw [hd,h.cap_step s.atomic hs,← hd,(h.diagonal i).2,Function.iterate_succ_apply']
  exact h.fill (.ground hv)

theorem cover_limit (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Hole P b A d F) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hv : Tree D.1 (F x)) : Covered P b D := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have hl := h.fs_omega hx hc
  apply cover_fs s he hv (hl 0).1
  intro j
  have hf := fs_ot_lt ht.data.2.2.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
  let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
  have hb := ht.path ht.cut.last rfl B.2.1
  rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  refine ⟨⟨_,down d h.pos A hs (BMRank.le B.2.1)⟩,?_⟩
  rw [(hl j).2]; exact h.fill (.ground hb)

theorem cover_inner (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Hole P b A d F) (hf : Full (d+1) L y)
    (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = A ++ (d,1,0)::L ++ liftBy (d+1) M)
    (hv : Tree D.1 (F (Low.part (app y x)))) : Covered P b D := by
  let u := app y (evaluate (expand M 1))
  rw [Groups.successor ht hm hz,← app_assoc] at hv
  have hc : cof (Low.part (app u one)) = .omega := cof_succ_arg _ _
  have hl := h.fs_omega (by simp [Low.part] : Low.part (app u one) ≠ z) hc
  apply cover_fs s he hv (hl 0).1
  intro n
  refine ⟨trio.step D n,?_⟩
  change Represents P b (expand D.1 n) (fs (F (Low.part (app u one))) (natT n))
  rw [hd,duplicate _ hf ht hm hz,(hl n).2,Low.part,fs_succ_arg]
  exact h.fill (Full.copies (hf.join (.ground (ht.child hm 1).1)) n).word

theorem cover_outer (ha : Atomic P) (hf : Full 1 L y)
    (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M)
    (hv : Tree D.1 (psi z (app b (app y x)) z)) : Covered P b D := by
  have hn : D.1 ≠ [] := by rw [hd]; simp [ha.1]
  have hc : (trio.step D 1).1 = P ++ L ++ liftBy 1 (expand M 1) := by
    change expand D.1 _ = _
    rw [hd,single _ _ hm]
  have hh : D.1 = (trio.step D 1).1 ++ [(1,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have he : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    have he' : M = expand M 1 ++ [(0,0,0)] := by
      rw [expand_one,← he,List.take_append_getElem,show M.length-1+1 = M.length by omega,
        List.take_length]
    rw [hd,hc]
    conv_lhs => rw [he']
    simp [lift_shift,TRIO.shiftr01,List.append_assoc]
  intro E ha' hl
  refine ⟨trio.step D 1,?_,BMRank.decrease ⟨hn,_,rfl⟩,
    psi z (app b (app y (evaluate (expand M 1)))) z,?_,?_⟩
  · have he := Peel.lex.mp hl
    rw [hh] at he
    rcases Snoc.no_gap ha' (by rw [hc]; simp [ha.1]) he with he|he
    · rw [show E = trio.step D 1 from Subtype.ext he]
    exact (Peel.lex.mpr he).le
  · rw [hc]
    exact (Hole.root hf).fill (.ground (ht.child hm 1).1)
  have ho := hv.data.2.2.ot
  rw [Groups.successor ht hm hz,← app_assoc,← app_assoc] at ho
  have hy := (fs_ot_lt ho ⟨isOT_natT 1,by rw [cof_succ_arg]; exact ⟨1,rfl⟩⟩).1
  rw [fs_succ_arg,mulT,mulT,app_z_right,app_assoc] at hy; exact hy


theorem exhaust (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hr : Represents P b D.1 y) (ho : isOT y = true)
    (ha : Atomic E.1) (hp : TRIO.seqlex P E.1) (hl : rank E ≤ rank D) :
    Represents P b E.1 (evaluate E.1) ∧ isOT (evaluate E.1) = true := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing y with
  | h D ih =>
    have ht := resolve s he hr ho
    rcases hl.eq_or_lt with hh|hh
    · rw [Common.injective hh,ht.eval]
      exact ⟨hr,ho⟩
    suffices hc : Covered P b D by
      obtain ⟨B,hb,hk,v,hv,ho'⟩ := hc E ha hh
      exact ih B (BMRank.rank_lt_iff.mp hk) hv ho' hb
    rcases focus hr with ⟨hd,rfl⟩|⟨A,d,F,hf,h'⟩
    · have hx := Peel.lex.mp hh
      rw [hd] at hx; exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
    rcases h' with ⟨hd,rfl⟩|⟨M,x,hM,hm,hd,rfl⟩
    · exact cover_diagonal s he hf hd ht
    by_cases hz : col M (M.length-1) = (0,0,0)
    · cases hf with
      | root hw => exact cover_outer s.atomic hw hM hm hz hd ht
      | child h hw => exact cover_inner s he h hw hM hm hz hd ht
    exact cover_limit s he hf hM hm hz hd ht

theorem range (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hr : Represents P b D.1 y) (ho : isOT y = true) : Low.Range P D.1 := by
  intro E hc hp hl
  obtain ⟨h,ho'⟩ := exhaust s he hr ho hc.1 hp (Criterion.lex_le hl)
  refine ⟨resolve s he h ho',?_⟩
  obtain ⟨M,x,hw,hy,hx⟩ := h
  rw [hx] at ho'
  rw [hy,raw s he hw (hy ▸ E.2) ho']; exact isOT_arg ho'

theorem range_limit (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hb : Om two ≤ b) (h : Low.Large P (Om two)) (hs : standard (limit P)) :
    Low.Range P (limit P) := by
  have ht := limit_tree s he hb h hs
  have hr : Snoc.Ready (limit P) := by
    refine ⟨?_,?_⟩
    · unfold Certified; rw [ht.eval]; exact ht
    rw [limit_raw s h hs,he]; exact isOT_arg ht.data.2.2.ot
  apply Low.Range.step hs (limit_atomic s.atomic).1 hr
  intro n
  cases n with
  | zero => rw [limit_expand,show branch 1 0 = [] from rfl,List.append_nil]; exact .refl _
  | succ n =>
    apply range (D := ⟨_,.exp (n+1) hs.1,expand_ne_SRO hs.1 _⟩) s he
      (y := psi z (app b (height (n+1))) z)
    · exact ⟨_,_,branch_word 1 (n+1),limit_expand _ _,rfl⟩
    rw [← limit_fs_eq]
    exact (fs_ot_lt ht.data.2.2.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).1

#print axioms exhaust
#print axioms range_limit
end Ytosk.Inverse.Woods

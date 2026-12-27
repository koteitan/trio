import Inverse.Sibling

/-! # Removing the closed (110)(210) subinterval at every gap -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Markers Groups
open Third (span)
open Principal (standard)
variable {D : trio.State} {P : Mat} {k : Nat} {x : T} {L : List (Mat × T)} {W : List Mat}

theorem large (he : Snoc.arg P = tw x (k+1)) (hp : one < x) (y : T) :
    Low.Large P y := by
  intro q hq
  rw [he] at hq
  change q ∈ [Om (tw x k)] at hq
  rw [List.mem_singleton.mp hq]
  exact (psi_lt_psi.mpr (.inl (tw_ge k hp))).le

theorem pack_arg (hs : standard (pack k W)) (hp : Placed k (W.map label)) :
    Snoc.arg (pack k W) = tw (omega (arg (W.map label))) (k+1) := by
  cases W with
  | nil =>
    rw [show pack k [] = stem k by simp [pack,Groups.chain,pieces]]
    exact (Strip.stem_data k).2.1
  | cons M W =>
    have hx := hp.arg_small.1.outer hp.arg_small.2
    exact (Groups.data (rfl : pack k (M::W) = Groups.chain k ((M::W).map label)) (by simp)
      hp.1 hx hs.1 hs.2).2.1

theorem fork (ht : Sound L) (hs : standard (Groups.chain k L)) :
    Sibling.Fork (Groups.chain k L) (span k-1) := by
  have hl : 2 ≤ span k := by unfold span; omega
  have he : (Groups.chain k L).take (span k) = Mlen (span k) := by
    rw [← Layers.stem_size,Groups.chain,List.take_left,Layers.stem_size]; rfl
  refine ⟨by omega,by rw [Layers.chain_size,Layers.size]; omega,?_,?_⟩
  · rw [← col_take _ (by omega : span k-1 < span k),he,Mlen_col (by omega)]
    simp [bcol,show span k-1 ≠ 0 by omega,show (span k-1-1)%3 = 0 by unfold span; omega]
  intro j hj hj'
  have hv := view (rfl : Groups.chain k L = stem k ++ pieces L) ht (consistent hs.1 hs.2)
  exact hv.past j (by rw [Layers.stem_size]; omega) hj'

structure Gate (P : Mat) : Prop where
  base : Base P
  big : ∀ x, Low.Large P x
  ext : standard (P ++ [(1,1,1)])
  endpoint : standard (Low.limit P)

theorem Gate.closed (h : Gate P) : Low.Range P (Low.limit P) :=
  Low.range_limit h.base.seed (h.big _) h.endpoint

theorem Gate.top (h : Gate P) : Graft.Seed (Low.limit P) (Low.lastArg (Snoc.arg P)) :=
  (Low.limit_seed h.base.seed (h.big _) h.endpoint).1

theorem initial (hc : Limit.Core D) (ih : Earlier D)
    (h : Between D (Snoc.first k).1 (1,1,1)) : Gate (Snoc.first k).1 := by
  have hb := base_low hc ih h
  cases k with
  | zero =>
    have he := h.upper
    rw [← stem_eq] at he
    exact (seqlex_irrefl _ (TRIO.seqlex_trans (above_zero hc) he)).elim
  | succ k =>
    have he : (Snoc.first (k+1)).1 = Mlen (1+3*(k+1)) := expand_SRO_eq _
    have ht := first_arg k
    rw [← tw_snoc one (k+1)] at ht
    refine ⟨hb,large ht (by decide),h.standard,
      Sibling.limit_std hb.seed.atomic ?_ ?_ h.standard⟩
    · rw [he,Mlen_length]; omega
    rw [he,Mlen_col (by omega)]; rfl

theorem branch (hc : Limit.Core D) (ih : Earlier D) (h : Gap D k W) :
    Gate (pack k W) ∧ standard (pack k W ++ [(2,0,0)]) ∧ standard (pack k W ++ [(2,1,0)]) := by
  obtain ⟨hb,hp⟩ := base_high hc ih h
  have hs : standard (pack k W) := ⟨hb.seed.tree.data.1,hb.seed.tree.data.2.1⟩
  have hf := fork (k := k) hp.1 hs
  obtain ⟨h1,h2,h3⟩ := hf.siblings hb.seed.atomic h.1.standard
  have hx := hp.arg_small.1.outer hp.arg_small.2
  refine ⟨⟨hb,large (pack_arg hs hp) hx.pos,h3,Sibling.limit_std hb.seed.atomic ?_ ?_ h3⟩,h2,h1⟩
  · rw [pack,Layers.chain_size,Layers.size]; unfold span; omega
  rw [pack,Groups.chain,← col_take _ (by rw [Layers.stem_size]; unfold span; omega :
    1 < (stem k).length),List.take_left,stem,Mlen_col (by unfold width; omega)]; rfl


def Late (D : trio.State) (P : Mat) : Prop :=
  (∃ Q, D.1 = Low.limit P ++ Q ∧ Q ≠ []) ∨
  ∃ a Q, D.1 = Graft.diag P ++ a::Q ∧ (a = (2,2,0) ∨ a = (2,2,1))

theorem late (hh : TRIO.seqlex (Low.limit P) D.1) {Q : Mat}
    (hd : D.1 = P ++ (1,1,0)::Q) : Late D P := by
  have he : D.1 = Graft.diag P ++ Q := by rw [Graft.diag,List.append_assoc]; exact hd
  rw [Low.limit,he,TRIO.seqlex_append_cancel] at hh
  cases Q with
  | nil => contradiction
  | cons a Q =>
    rcases hh with h|⟨rfl,h⟩
    · right
      refine ⟨a,Q,he,?_⟩
      have hi := (sInvX_std' D.2.1).resolve_left D.2.2
      have hl : P.length+1 < D.1.length := by rw [hd]; simp
      have hb : col D.1 P.length = (1,1,0) := by
        rw [hd]; exact Blocks.col_right P ((1,1,0)::a::Q) 0
      have hc : col D.1 (P.length+1) = a := by
        rw [← Graft.diag_len,he]; exact Blocks.col_right _ (a::Q) 0
      have hp : par D.1 0 (P.length+1) = some P.length := by
        rw [par0_spec,e0_of_col hc,e0_of_col hb]
        exact ⟨by omega,by unfold TRIO.collt at h; omega,by intro j hj hj'; omega⟩
      have hx := hi.r0p _ _ hp
      have hy := hi.r1s _ _ hp
      have hz := hi.z2 (P.length+1)
      have hn : a ≠ (2,1,1) := by
        intro h'
        have hv := hi.loc.2.2.1 _ _ (mem_children_iff.mpr ⟨hl,hp⟩)
          (by rw [hc,h',bump,e0_of_col hb,e1_of_col hb])
        rw [e2_of_col hb] at hv; contradiction
      rw [e0_of_col hc,e0_of_col hb] at hx
      rw [e1_of_col hc,e1_of_col hb] at hy
      rw [e2_of_col hc] at hz
      rcases a with ⟨a,b,c⟩
      simp only [TRIO.collt,ne_eq,Prod.mk.injEq] at hn h hx hy hz ⊢; omega
    left
    exact ⟨Q,by rw [Low.limit,List.append_assoc]; exact he,TRIO.seqlex_nil_iff.mp h⟩

def Side (D : trio.State) (P : Mat) : Prop :=
  ∃ a Q, D.1 = P ++ a::Q ∧ (a = (1,1,1) ∨ a = (2,0,0) ∨ a = (2,1,0))

theorem complete_of_late
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, Gate P → Late D P → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, Gate (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_outside
  intro D ih hc ha hb
  have go (P : Mat) (h : Gate P) (hl : TRIO.seqlex P D.1)
      (Q : Mat) (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 := by
    by_cases hh : TRIO.seqlex (Low.limit P) D.1
    · exact low D ih hc P h (late hh hd)
    exact h.closed D hc hl hh
  rcases split hc ha hb with ⟨k,he⟩|⟨k,he⟩|⟨k,W,he⟩
  · apply Strip.ready he _ ih
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at he
    have hh := above_zero hc
    rw [he] at hh; exact seqlex_irrefl _ hh
  · obtain ⟨Q,hd,_⟩ := only_low hc he
    exact go _ (initial hc ih he) he.lower Q hd
  obtain ⟨a,Q,hd,hq⟩ := four hc he
  have ht := (branch hc ih he).1
  rcases hq with rfl|hq
  · exact go _ ht he.1.lower Q hd
  exact high D ih hc k W ht he ⟨a,Q,hd,hq⟩

#print axioms Gate.closed
#print axioms branch
#print axioms complete_of_late
end Ytosk.Inverse.Gaps

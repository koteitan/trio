import Inverse.Stem

/-! # Common prefix data at the two kinds of open intervals -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Markers Groups
open BMRank (rank)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {k n : Nat} {D E : trio.State} {M P : Mat} {W : List Mat} {x : T}
  {c : Nat × Nat × Nat}

theorem first_arg (k : Nat) : Snoc.arg (A k).1 = tw one (k+2) := by
  have aux {L : Nat} (hl : L = 1 + 3*(k+1)) (ρ : Valn) (hc : Cons (Mlen L) ρ) :
      sumN ((children (Mlen L) 0).map (cnt (Mlen L) ρ 0)) = tw one (k+2) := by
    have hf : BaseFit L one := .inl ⟨by omega,rfl⟩
    have he := cons_unique hc (bval_cons hf) (brk_rk le_rfl)
    have hm : (children (Mlen L) 0).map (cnt (Mlen L) ρ 0) =
        (children (Mlen L) 0).map (cnt (Mlen L) (bval L one) 0) := by
      apply List.map_congr_left
      intro i hi
      rw [cnt,cnt,(he i (mem_children hi).2).1]
    obtain ⟨l,hh,ht⟩ := Mlen_children_0 (L := L) (by omega)
    have ho := bval_ot_o hf (show 1 < L by omega)
    rw [hm,hh,List.map_cons,cnt_root (by rw [hh];simp),if_pos rfl,sumN_cons_zeros ho ?_]
    · change tw one (Kd L 1 + 1) = _
      rw [show Kd L 1 + 1 = k+2 by unfold Kd; omega]
    intro t ht'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
    rw [cnt_root (by rw [hh]; exact List.mem_cons_of_mem _ hj),if_neg (by have := ht j hj; omega)]
  have he : (A k).1 = Mlen (1+3*(k+1)) := expand_SRO_eq _
  have hc := consistent (A k).2.1 (A k).2.2
  unfold Snoc.arg
  rw [he] at hc ⊢
  exact aux rfl _ hc

theorem Between.base (hn : P ≠ []) (h : Between D P c) (hc : Limit.Core D) (ih : Earlier D) :
    Atomic P ∧ Certified P ∧ ∃ B : trio.State, B.1 = P ∧ rank B < rank D := by
  obtain ⟨B,hb⟩ := prefix_state (E := ⟨_,h.standard⟩) (P := P) (Q := [c]) rfl
  have hl : rank B < rank D := Peel.lex.mpr (by rw [hb]; exact h.lower)
  refine ⟨?_,hb ▸ ih B (BMRank.rank_lt_iff.mp hl),B,hb,hl⟩
  obtain ⟨a,Q,hq,_⟩ := h.start
  refine ⟨hn,?_⟩
  intro i hi hi'
  have hv := hc.1.2 i hi (by rw [hq,List.length_append]; omega)
  simpa [hq,entry,List.getD_eq_getElem?_getD,List.getElem?_append_left hi'] using hv

structure Base (P : Mat) : Prop where
  seed : Graft.Seed P (Snoc.arg P)
  large : ∀ m, Powers.Large P m

theorem make_base (ha : Atomic P) (ht : Certified P)
    (hx : isOT x = true) (hp : one < x)
    (hr : Snoc.arg P = tw x (k+1)) (he : evaluate P = F k x) : Base P := by
  have hl : ∀ m, Powers.Large P m := by
    intro m q hq
    rw [hr] at hq
    change q ∈ [Om (tw x k)] at hq
    rw [List.mem_singleton.mp hq]
    exact (psi_lt_psi.mpr (.inl (tw_ge k hp))).le
  refine ⟨⟨ha,?_,by rw [hr]; exact tw_ot hx _,fun q hq => (Powers.part_le 0).trans (hl 0 q hq)⟩,hl⟩
  unfold Certified at ht
  rw [he] at ht
  rw [hr]; exact ht


theorem above_zero (hc : Limit.Core D) : TRIO.seqlex (stem 0) D.1 :=
  TRIO.seqlex_trans (by exact .inr ⟨rfl,.inr ⟨rfl,by intro h; contradiction⟩⟩ :
    TRIO.seqlex (stem 0) Series.summit) hc.2.1

theorem base_low (hc : Limit.Core D) (ih : Earlier D)
    (h : Between D (Snoc.first k).1 (1,1,1)) : Base (Snoc.first k).1 := by
  obtain ⟨ha,ht,_⟩ := h.base (Forest.base _).1 hc ih
  cases k with
  | zero =>
    have he := h.upper
    rw [← stem_eq] at he
    exact (seqlex_irrefl _ (TRIO.seqlex_trans (above_zero hc) he)).elim
  | succ k =>
    apply make_base (x := Om one) (k := k) ha ht (by decide) (by decide)
    · rw [tw_snoc]; exact first_arg k
    exact (eval_top k).trans (top_eq k)

theorem base_high (hc : Limit.Core D) (ih : Earlier D) (h : Gap D k W) :
    Base (pack k W) ∧ Placed k (W.map label) := by
  obtain ⟨ha,ht,B,hb,hl⟩ := h.1.base
    (List.length_pos_iff.mp (by rw [pack,Groups.chain,List.length_append,Layers.stem_size]
                                unfold Third.span; omega)) hc ih
  have he : rank B < rank (A k) := hl.trans (Peel.lex.mpr (TRIO.seqlex_trans h.1.upper h.2))
  have hp := placed hb he (fun E hr => ih E (hr.trans (BMRank.rank_lt_iff.mp hl)))
  refine ⟨?_,hp⟩
  cases W with
  | nil =>
    have hs := (Strip.stem_data k).2
    rw [show pack k [] = stem k by simp [pack, Groups.chain, pieces]] at ha ht ⊢
    exact make_base (P := stem k) ha ht (by decide : isOT wT = true) (by decide) hs.1 hs.2
  | cons M W =>
    have hx := hp.arg_small.1.outer hp.arg_small.2
    have hd := Groups.data (rfl :
        pack k (M::W) = Groups.chain k ((M::W).map label)) (by simp)
      hp.1 hx ht.data.1 ht.data.2.1
    exact make_base ha ht hx.single.1 hx.pos hd.2.1 hd.2.2

theorem complete_of_intervals (h : ∀ D : trio.State, Earlier D → Limit.Core D →
    ∀ P, Base P → ∀ a Q, D.1 = P ++ a::Q →
    (a = (1,1,0) ∨ a = (1,1,1) ∨ a = (2,0,0) ∨ a = (2,1,0)) → Snoc.Ready D.1) :
    Complete := by
  apply complete_of_outside
  intro D ih hc ha hb
  rcases split hc ha hb with ⟨k,he⟩|⟨k,he⟩|⟨k,W,he⟩
  · apply Strip.ready he _ ih
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at he
    have hh := above_zero hc
    rw [he] at hh; exact seqlex_irrefl _ hh
  · obtain ⟨Q,hd,_⟩ := only_low hc he
    exact h D ih hc _ (base_low hc ih he) _ Q hd (.inl rfl)
  obtain ⟨a,Q,hd,hq⟩ := four hc he
  exact h D ih hc _ (base_high hc ih he).1 _ Q hd hq

#print axioms base_low
#print axioms base_high
#print axioms complete_of_intervals
end Ytosk.Inverse.Gaps

import Inverse.Terminal

/-! # Every remaining standard matrix lies in a gap ending at (111) or (211) -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Markers Groups
open BMRank (rank)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {k n i : Nat} {D E P : trio.State} {M N : Mat} {W : List Mat}

theorem cap_eq (k : Nat) (W : List Mat) :
    pack k (W ++ [[]]) = pack k W ++ [(2,1,1)] := pack_snoc k W []

theorem pieces_labels (M : Mat) (n : Nat) :
    pieces (List.replicate n (M,z)) = pieces ((List.replicate n M).map label) := by
  simp [pieces,List.flatMap_replicate,label]

theorem stays (k : Nat) (W : List Mat) (hm : M ≠ []) (hs : Principal.standard M) (n : Nat) :
    ∃ V : List Mat, V ≠ [] ∧ expand (pack k (W ++ [M])) (n+1) = pack k V := by
  rw [pack_snoc]
  by_cases hz : col M (M.length-1) = (0,0,0)
  · refine ⟨W ++ List.replicate (n+1) (expand M 1),by simp,?_⟩
    rw [piece_zero _ hm hz,pieces_labels,pack,pack,List.map_append,Groups.chain_append]
  have hh := Peel.move (⟨M,hs⟩ : trio.State) hm hz
  exact ⟨W ++ [expand M (n+1)],by simp,by rw [piece_step _ hh,pack_snoc]⟩

structure Between (D : trio.State) (M : Mat) (c : Nat × Nat × Nat) : Prop where
  lower : TRIO.seqlex M D.1
  upper : TRIO.seqlex D.1 (M ++ [c])
  standard : Principal.standard (M ++ [c])

theorem Between.start {c : Nat × Nat × Nat} (h : Between D M c) :
    ∃ a Q, D.1 = M ++ a::Q ∧ TRIO.collt a c := by
  obtain ⟨R,hR⟩ : ∃ R, D.1 = M ++ R := by
    by_contra! he
    have hh := TRIO.seqlex_of_sle_not_prefix (.inr h.upper) he []
    rw [List.append_nil] at hh
    exact (seqlex_irrefl _ (TRIO.seqlex_trans h.lower hh)).elim
  have hl := h.lower
  have hu := h.upper
  rw [hR,TRIO.seqlex_append_cancel] at hu
  cases R with
  | nil => rw [hR,List.append_nil] at hl; exact (seqlex_irrefl _ hl).elim
  | cons a Q =>
    refine ⟨a,Q,hR,?_⟩
    rcases hu with hh|⟨_,hh⟩
    · exact hh
    cases Q <;> contradiction

def Gap (D : trio.State) (k : Nat) (W : List Mat) :=
  Between D (pack k W) (2,1,1) ∧ TRIO.seqlex (pack k W ++ [(2,1,1)]) (A k).1

theorem last_std (he : E.1 = pack k (W ++ [M])) (hl : rank E < rank (A k)) :
    Principal.standard M := by
  obtain ⟨_,_,hb⟩ := window he hl
  have hh := hb.1 (label M) (by simp)
  obtain ⟨S,hs,_⟩ := hh
  change S.1 = M at hs
  subst M; exact S.2

theorem above (h : ¬ Branches D) (he : E.1 = pack k W)
    (hl : rank E < rank (A k)) (hr : rank D ≤ rank E) :
    ¬TRIO.seqlex (stem k) D.1 ∨ ∃ V, Gap D k V := by
  induction E using WellFounded.induction bm4_wf.transGen generalizing W with
  | h E ih =>
    cases W using List.reverseRecOn with
    | nil =>
      left
      have hh := Criterion.not_lex hr
      rw [he] at hh
      simpa [pack,Groups.chain,pieces] using hh
    | append_singleton W M =>
      have hh : rank D < rank E := hr.lt_of_ne (fun e => h ⟨k,W ++ [M],
        (congrArg Subtype.val (Common.injective e)).trans he,by simp,Peel.lex.mp (hr.trans_lt hl)⟩)
      have hn : E.1 ≠ [] := by
        intro e; rw [BMRank.empty e] at hh; exact not_lt_zero hh
      by_cases hm : M = []
      · subst M
        rw [cap_eq] at he
        obtain ⟨Q,hq⟩ := prefix_state he
        have hqe : rank Q < rank E := Peel.lex.mpr (by
          rw [he,hq]; exact TRIO.seqlex_prefix (by simp) _)
        rcases le_or_gt (rank D) (rank Q) with he'|he'
        · exact ih Q (BMRank.rank_lt_iff.mp hqe) hq (hqe.trans hl) he'
        have hx := Peel.lex.mp he'
        have hy := Peel.lex.mp hh
        have hz := Peel.lex.mp hl
        have hs := E.2
        rw [he] at hy hz hs
        rw [hq] at hx
        exact .inr ⟨W,⟨hx,hy,hs⟩,hz⟩
      rw [BMRank.eqn E hn,Ordinal.lt_iSup_iff] at hh
      obtain ⟨n,hg⟩ := hh
      have ht : trio.Rel (trio.step E (n+1)) E := ⟨hn,n+1,rfl⟩
      obtain ⟨V,_,hv⟩ := stays k W hm (last_std he hl) n
      have ht' : (trio.step E (n+1)).1 = pack k V := by
        change expand E.1 _ = _; rw [he,hv]
      exact ih _ (.single ht) ht' ((BMRank.decrease ht).trans hl)
        ((Order.lt_succ_iff.mp hg).trans (BMRank.le (expansion_reach E (Nat.le_succ n))))

theorem gaps (h : ¬ Branches D) (hl : rank D < rank (A k)) :
    ¬TRIO.seqlex (stem k) D.1 ∨ ∃ V, Gap D k V := by
  have hn := (Forest.base (k+1)).1
  rw [BMRank.eqn (A k) hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hg⟩ := hl
  have he : (B k (n+1)).1 = pack k [(B k n).1] := by
    rw [B_succ,pack,List.map_singleton,label,cons_chain]; simp [pieces]
  exact above h he (BMRank.decrease ⟨hn,n+1,rfl⟩)
    ((Order.lt_succ_iff.mp hg).trans (BMRank.le (expansion_reach (A k) (Nat.le_succ n))))

theorem stem_eq (k : Nat) : stem k = (Snoc.first k).1 ++ [(1,1,1)] := by
  change stem k = expand SRO k ++ _
  rw [expand_SRO_eq,stem,show width k-1 = 1+3*k+1 by unfold width; omega]
  unfold Mlen
  rw [List.range_succ,List.map_append,List.map_singleton]
  simp [bcol]

theorem stem_state (k : Nat) : Principal.standard (stem k) := by
  have hs : (B k 1).1 = stem k ++ [(2,1,1)] := by rw [B_one,chunk_eq]
  obtain ⟨S,he⟩ := prefix_state hs
  rw [← he]; exact S.2

theorem marker (hc : Limit.Core D) (ha : ∀ k, D ≠ A k) :
    ∃ k, rank (Snoc.first k) < rank D ∧ rank D < rank (A k) := by
  have hu := Common.below D
  rw [Common.height_eq,Ordinal.lt_iSup_iff] at hu
  have he : ∃ k, rank D < rank (A k) := by
    obtain ⟨k,hk⟩ := hu
    exact ⟨k,(Order.lt_succ_iff.mp hk).lt_of_ne fun e => ha k (Common.injective e)⟩
  classical
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  generalize hh : Nat.find he = k
  cases k with
  | zero => exact Peel.lex.mpr (TRIO.seqlex_trans (by exact .inr ⟨rfl,by intro h; contradiction⟩ : TRIO.seqlex (Snoc.first 0).1
      Series.summit) hc.2.1)
  | succ k =>
    exact (le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he))).lt_of_ne
      (fun e => ha k (Common.injective e.symm))

theorem split (hc : Limit.Core D) (ha : ∀ k, D ≠ A k) (hb : ¬ Branches D) :
    (∃ k, D.1 = stem k) ∨ (∃ k, Between D (Snoc.first k).1 (1,1,1)) ∨
      ∃ k W, Gap D k W := by
  obtain ⟨k,h0,h1⟩ := marker hc ha
  rcases gaps hb h1 with hs|⟨W,hw⟩
  · rcases TRIO.seqlex_total D.1 (stem k) with he|he|he
    · exact .inl ⟨k,he⟩
    · have ht := stem_state k
      rw [stem_eq] at ht he
      exact .inr (.inl ⟨k,Peel.lex.mp h0,he,ht⟩)
    contradiction
  exact .inr (.inr ⟨k,W,hw⟩)

theorem options (hc : Limit.Core D) (hi : 0 < i) (hl : i < D.1.length)
    (hu : TRIO.collt (col D.1 i) (2,1,1)) :
    col D.1 i = (1,1,0) ∨ col D.1 i = (1,1,1) ∨
    col D.1 i = (2,0,0) ∨ col D.1 i = (2,1,0) := by
  have h := (sInvX_std' D.2.1).resolve_left D.2.2
  have h0 := hc.1.2 i hi hl
  have hh := hc.2.2.1 i hl
  have hz := h.z2 i
  have hx := h.r12 i
  have he : entry D.1 0 i = 1 → entry D.1 1 i ≤ 1 := by
    intro ht
    have hp : par D.1 0 i = some 0 := by
      rw [par0_spec,h.e00,ht]
      exact ⟨hi,by decide,fun j hj hj' => hc.1.2 _ hj (hj'.trans hl)⟩
    have hb := h.r1s _ _ hp
    rw [h.r01 _ h.e00] at hb; exact hb
  simp only [col_eq_entries,TRIO.collt,ne_eq,Prod.mk.injEq] at hu hh ⊢
  omega

theorem four (hc : Limit.Core D) (h : Gap D k W) :
    ∃ a Q, D.1 = pack k W ++ a::Q ∧
      (a = (1,1,0) ∨ a = (1,1,1) ∨ a = (2,0,0) ∨ a = (2,1,0)) := by
  obtain ⟨a,Q,hd,hu⟩ := h.1.start
  have he : col D.1 (pack k W).length = a := by
    rw [hd]; exact Blocks.col_right _ (a::Q) 0
  refine ⟨a,Q,hd,?_⟩
  rw [← he] at hu ⊢
  apply options hc _ _ hu
  · rw [pack,Groups.chain,List.length_append,Layers.stem_size]; unfold Third.span; omega
  rw [hd,List.length_append]; simp

theorem only_low (hc : Limit.Core D) (h : Between D (Snoc.first k).1 (1,1,1)) :
    ∃ Q, D.1 = (Snoc.first k).1 ++ (1,1,0)::Q ∧ Q ≠ [] := by
  obtain ⟨a,Q,hd,hu⟩ := h.start
  have he : col D.1 (Snoc.first k).1.length = a := by
    rw [hd]; exact Blocks.col_right _ (a::Q) 0
  have hh := hc.1.2 (Snoc.first k).1.length (List.length_pos_iff.mpr (Forest.base k).1)
    (by rw [hd,List.length_append]; simp)
  have ht := hc.2.2.1 (Snoc.first k).1.length (by rw [hd,List.length_append]; simp)
  have hr := ((sInvX_std' D.2.1).resolve_left D.2.2).r12 (Snoc.first k).1.length
  rw [← he] at hu
  have hv : col D.1 (Snoc.first k).1.length = (1,1,0) := by
    simp only [col_eq_entries,TRIO.collt,ne_eq,Prod.mk.injEq] at hu ht ⊢
    omega
  rw [hv] at he
  refine ⟨Q,by rw [he]; exact hd,?_⟩
  rintro rfl
  apply hc.2.2.2
  rw [hd,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact (Blocks.col_right _ [a] 0).trans he.symm

#print axioms split
#print axioms four
#print axioms only_low
end Ytosk.Inverse.Gaps

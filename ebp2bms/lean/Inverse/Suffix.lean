import Inverse.Sum

/-! # Descent and cofinality when the final (211) has a nonempty forest -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open Stack (Tree)
variable {M N : Mat} {k n : Nat} {x y : T} {L : List (Mat × T)} {D : trio.State}

theorem Placed.copies (h : Placed k L) (ht : Tree M x) (hx : Small k x) (n : Nat) :
    Placed k (L ++ List.replicate n (M,x)) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hl|hr
    · exact h.1 p hl
    rw [(List.mem_replicate.mp hr).2]; exact ht
  intro p hp
  rcases List.mem_append.mp hp with hl|hr
  · exact h.2 p hl
  rw [(List.mem_replicate.mp hr).2]; exact hx.bound

theorem chain_append (k : Nat) (L R : List (Mat × T)) :
    chain k (L ++ R) = chain k L ++ pieces R := by
  simp [chain,pieces,List.append_assoc]

theorem snoc (k : Nat) (L : List (Mat × T)) (M : Mat) (x : T) :
    chain k (L ++ [(M,x)]) = chain k L ++ piece M := by
  simp [chain_append,pieces]

theorem atomic (he : N = chain k L) (hn : L ≠ []) (ht : Sound L)
    (hs : Std N) (hs' : N ≠ SRO) : Atomic N := by
  have h := (facts he hn ht (consistent hs hs')).1
  have hh := h.size
  refine ⟨List.length_pos_iff.mp (by unfold width at hh; omega),?_⟩
  intro i hi hl
  by_cases hi' : i < width k
  · rw [h.ent hi']
    exact (chunk_atom k).2 _ hi (by simpa [chunk])
  exact lt_of_lt_of_le (by decide : 0 < 2) (h.past i (by omega) hl)

theorem copies_data (h : Placed k L) (ht : Tree M x) (hx : Small k x) (hp : 0 < n)
    (he : N = chain k L ++ pieces (List.replicate n (M,x))) (hs : Std N) (hn : N ≠ SRO) :
    (valuation N).o 0 = node k (arg L) (mulT (omega x) n) ∧
    isOT (Snoc.arg N) = true ∧ evaluate N = node k (arg L) (mulT (omega x) n) := by
  rw [← chain_append] at he
  have hh := h.copies ht hx n
  have hr := hh.arg_small
  have hv := hr.1.outer hr.2
  have hl : L ++ List.replicate n (M,x) ≠ [] := by simp [hp.ne']
  obtain ⟨ho,ha,he'⟩ := data he hl hh.1 hv hs hn
  rw [node,← arg_copies (M := M) h hx n,ha]
  exact ⟨ho,tw_ot hr.1.power.ot _,he'⟩

theorem snoc_data (h : Placed k L) (ht : Tree M x) (hx : Small k x)
    (he : N = chain k L ++ piece M) (hs : Std N) (hn : N ≠ SRO) :
    (valuation N).o 0 = node k (arg L) (omega x) ∧
    isOT (Snoc.arg N) = true ∧ evaluate N = node k (arg L) (omega x) := by
  have hd := copies_data h ht hx (show 0 < 1 by decide) (N := N)
    (by simpa [pieces] using he) hs hn
  simpa [mulT] using hd

theorem limit_case (h : Placed k L) (ht : Tree M x) (hx : Small k x)
    (hm : M ≠ []) (hz : col M (M.length-1) ≠ (0,0,0))
    (he : N = chain k L ++ piece M) (hs : Std N) (hn : N ≠ SRO) : Remaining.At N := by
  have hv := (snoc_data h ht hx he hs hn).2.2
  have ha := h.arg_small.1
  have hp : z < x := (z_le _).trans_lt (ht.child hm 0).2
  have hc := (Tower.limit_cof ht hm hz).2
  refine ⟨hv.symm ▸ node_ot ha hx.power hx.positive,?_⟩
  intro i
  obtain ⟨u,hu,hu',hg⟩ := node_cofinal ha hx.power hx.positive i
  obtain ⟨v,hv',hvx,hg'⟩ := Continuity.threshold hx.ot hx.bound hp hu hu'
  obtain ⟨j,hj⟩ := fs_cof_omega x hx.ot hc _ hv' hvx
  have hj' := fs_ot_lt hx.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
  have hh : fs x (natT j) < evaluate ht.cut.last.1 := by
    change _ < evaluate M; rw [ht.eval]; exact hj'.2
  obtain ⟨m,hb⟩ := ht.cut.covers _ .refl _ hj'.1 hh
  let l := max (i+2) m
  have hle : m ≤ l := le_max_right _ _
  have hh' : expand N l = chain k L ++ piece (expand M l) := by
    have hm' : Third.Moves M := Peel.move ht.cut.last hm hz
    rw [he,piece_step _ hm']
  obtain ⟨ht',hl⟩ := ht.child hm l
  have hy : Small k (evaluate (expand M l)) := ⟨ht'.data.2.2.ot,hl.trans hx.bound⟩
  have hd := snoc_data h ht' hy hh' (.exp _ hs) (expand_ne_SRO hs _)
  refine ⟨l,le_max_left _ _,?_⟩
  rw [hv,hd.2.2]
  refine ⟨(hg _ hy.power (hg' _ hy.ot hy.bound ?_)).le,
    node_lt ha hy.power hx.power (omega_lt_omega hy.ot hx.ot hl)⟩
  exact (hj.trans_le hb).trans_le (ht'.cut.upper (A := trio.step ht.cut.last m)
    (expansion_reach ht.cut.last hle))

theorem succ_case (h : Placed k L) (ht : Tree M x) (hx : Small k x)
    (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : N = chain k L ++ piece M) (hs : Std N) (hn : N ≠ SRO) : Remaining.At N := by
  have hv := (snoc_data h ht hx he hs hn).2.2
  have ha := h.arg_small.1
  obtain ⟨ht',hl⟩ := ht.child hm 1
  have hy : Small k (evaluate (expand M 1)) := ⟨ht'.data.2.2.ot,hl.trans hx.bound⟩
  have hsucc := successor ht hm hz
  refine ⟨hv.symm ▸ node_ot ha hx.power hx.positive,?_⟩
  intro i
  obtain ⟨u,hu,hu',hg⟩ := node_cofinal ha hx.power hx.positive i
  rw [hsucc] at hu'
  obtain ⟨m,hm',hb,hb'⟩ := mul_above hy hu hu' (i+2)
  rw [← hsucc] at hb'
  have hh : expand N m = chain k L ++ pieces (List.replicate m (expand M 1,evaluate (expand M 1))) := by
    rw [he,piece_zero _ hm hz]
    simp [pieces,List.flatMap_replicate]
  have hy' : Small k (mulT (omega (evaluate (expand M 1))) m) :=
    ⟨isOT_mulT hy.power.ot hy.single.2 m,hb'.trans hx.power.bound⟩
  have hd := copies_data h ht' hy (by omega : 0 < m) hh (.exp _ hs) (expand_ne_SRO hs _)
  refine ⟨m,hm',?_⟩
  rw [hv,hd.2.2]
  exact ⟨(hg _ hy' hb).le,node_lt ha hy' hx.power hb'⟩

theorem snoc_ready (h : Placed k L) (ht : Tree M x) (hx : Small k x) (hm : M ≠ [])
    (he : D.1 = chain k L ++ piece M) (ih : Earlier D) : Snoc.Ready D.1 := by
  have hs := D.2
  obtain ⟨ho,ha,_⟩ := snoc_data h ht hx he hs.1 hs.2
  refine ⟨certify ih ?_ ?_ ?_,ha⟩
  · have hv : D.1 = chain k (L ++ List.replicate 1 (M,x)) := by
      simpa [chain_append,pieces] using he
    exact atomic hv (by simp) (h.copies ht hx 1).1 hs.1 hs.2
  · rw [ho]; exact node_ot h.arg_small.1 hx.power hx.positive
  by_cases hz : col M (M.length-1) = (0,0,0)
  · exact succ_case h ht hx hm hz he hs.1 hs.2
  exact limit_case h ht hx hm hz he hs.1 hs.2

def pack (k : Nat) (W : List Mat) := chain k (W.map label)

theorem pack_snoc (k : Nat) (W : List Mat) (M : Mat) :
    pack k (W ++ [M]) = pack k W ++ piece M := by
  rw [pack,List.map_append,List.map_singleton,label,snoc]; rfl

theorem pack_ready {W : List Mat} (he : D.1 = pack k (W ++ [M]))
    (hm : M ≠ []) (hl : TRIO.seqlex D.1 (A k).1) (ih : Earlier D) : Snoc.Ready D.1 := by
  have hp := placed he (Peel.lex.mpr hl) ih
  rw [List.map_append,List.map_singleton] at hp
  have hh : Placed k (W.map label) := ⟨fun _ h => hp.1 _ (List.mem_append_left _ h),
    fun _ h => hp.2 _ (List.mem_append_left _ h)⟩
  have ht : Certified M := hp.1 (label M) (by simp)
  have hx : Small k (evaluate M) := ⟨ht.data.2.2.ot,hp.2 (label M) (by simp)⟩
  exact snoc_ready hh ht hx hm (he.trans (pack_snoc k W M)) ih

def Covered (D : trio.State) := ∃ k W M,
    D.1 = pack k (W ++ [M]) ∧ M ≠ [] ∧ TRIO.seqlex D.1 (A k).1

theorem complete_of_rest (h : ∀ D : trio.State, Earlier D → Limit.Core D →
    (∀ k, D ≠ A k) → ¬ Reducible D.1 → ¬ Covered D → Snoc.Ready D.1) : Complete := by
  apply complete_of_core
  intro D ih hc ha hb
  by_cases he : Covered D
  · obtain ⟨k,W,M,hM,hn,hl⟩ := he
    exact pack_ready hM hn hl ih
  exact h D ih hc ha hb he

#print axioms pack_ready
#print axioms complete_of_rest
end Ytosk.Inverse.Groups

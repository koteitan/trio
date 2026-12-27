import Inverse.Runs

/-! # Evaluation across the repeated blocks, including normalization of the last child -/
namespace Ytosk.Inverse.Third
open T Markers
variable {M : Mat} {k m j q i p t : Nat} {ρ : Valn}

def base (j : Nat) := mulT wT j
def high (k j : Nat) := tw (base j) (k+1)
def out (k m j : Nat) := psi (base j) (high k m) z

theorem base_ot (j : Nat) : isOT (base j) = true := by
  have h := (valid 0 0 j).1
  rw [term_zero] at h; exact h

theorem mono : StrictMono base := by
  intro a b h
  have := term_mono 0 0 h
  rw [term_zero,term_zero] at this; exact this

theorem base_pos (j : Nat) : one < base (j+1) := by
  have h := term_pos 0 0 j
  rw [term_zero] at h; exact h

theorem base_lt (j : Nat) : base j < Om one := by
  cases j with
  | zero => exact z_lt_psi _ _ _
  | succ j => exact psi_lt_psi.mpr (.inl (by decide : z < one))

theorem add_base (j : Nat) : add (base j) wT = base (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change add (psi z one (base j)) (psi z one z) = psi z one (base (j+1))
    unfold wT at ih
    rw [add_psi_psi,if_neg (lt_irrefl _),ih]

theorem last_base (j : Nat) : last (base (j+1)) = wT := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem high_ot (k j : Nat) : isOT (high k j) = true := tw_ot (base_ot j) _

theorem out_ot (k m j : Nat) : isOT (out k m j) = true := by
  have ho := (valid k 1 m).1
  rw [term_succ,term_zero] at ho
  exact isOT_psi_iff.mpr ⟨base_ot j,high_ot _ _,rfl,z_le _,fun g hg =>
    comps_lt ho g (comps_mono (z_le _) hg)⟩

theorem high_gt (k j : Nat) : Om one < high k (j+1) :=
  psi_lt_psi.mpr (.inl (tw_ge k (base_pos j)))

theorem high_mono (k : Nat) : StrictMono (high k) := fun _ _ h => tw_lt (mono h) _

theorem high_fixed (k j : Nat) : omega (high k (j+1)) = high k (j+1) := by
  have he : ¬ high k (j+1) < E0 :=
    ((by decide : E0 < Om one).trans (high_gt _ _)).not_gt
  unfold high at *
  rw [tw,omega_big (high_ot k (j+1)) he]; rfl

theorem last_high (k j : Nat) : last (high k j) = high k j := rfl

theorem absorb (k j : Nat) : add (base j) (high k (j+1)) = high k (j+1) := by
  cases j with
  | zero => rfl
  | succ j =>
    change add (psi z one (base j)) (psi (tw (base (j+2)) k) z z) = _
    rw [add_psi_psi,if_pos (by exact (base_lt 1).trans (high_gt k (j+1)))]; rfl

theorem cut_high (k : Nat) (hl : j < m) :
    cut (add (base j) one) (high k m) = high k m := by
  have hh : base j < tw (base m) k := by
    cases k with
    | zero => exact mono hl
    | succ k =>
      cases m with
      | zero => omega
      | succ m => exact (base_lt _).trans (high_gt _ _)
  have hn : ¬ high k m < psi (add (base j) one) z z := by
    intro he
    have ht : add (base j) one ≤ tw (base m) k := by
      rw [add_one_eq_succ (base_ot j)]; exact Ytosk.succ_le_of_lt hh
    rcases lt_or_eq_of_le ht with h|h
    · exact (psi_lt_psi.mpr (.inl h)).not_gt he
    · rw [h] at he; exact (lt_irrefl _ he)
  rw [high,tw,cut,cut,if_neg (fun h => hn h.2)]

theorem normalize (hs : i ≤ j) (hl : j < m) {b : T} (hb : b < high k m) :
    sp (base i) b (out k m j) = out k m i := by
  have hh : psi (base i) z z < out k m j := by
    rcases hs.eq_or_lt with rfl|h
    · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
    exact psi_lt_psi.mpr (.inl (mono h))
  rw [out,sp,if_pos ⟨hb,hh⟩]
  simp only [cut_high k hl,sub]
  rw [if_neg (by exact lt_irrefl' _),add_z_right]; rfl

theorem compress (k : Nat) (hs : i ≤ j) (hl : j < m) :
    sf (psi (base i) (out k m j) z) = out k m i := by
  rw [sf,sf_ot (base_ot i),sf_ot (out_ot _ _ _),sf,add_z_right]
  exact normalize hs hl (z_lt_psi _ _ _)

theorem combine (k : Nat) (hl : j+1 < m) :
    sf (psi (base j) (add (high (k+1) (j+1)) (out (k+1) m (j+1))) z) =
    out (k+1) m j := by
  have hh : ¬ high (k+1) (j+1) < out (k+1) m (j+1) :=
    (psi_lt_psi.mpr (.inl ((base_lt _).trans (high_gt k j)))).not_gt
  rw [sf,sf_ot (base_ot j),sf_ot (isOT_add (high_ot _ _) (out_ot _ _ _)),sf,add_z_right]
  change sp (base j) z (add (psi (high k (j+1)) z z) (psi _ _ z)) = _
  rw [add_psi_psi,if_neg (by exact hh),add_z_left,sp,if_neg (fun h => lt_irrefl' z h.1),add_z_left]
  exact normalize (Nat.le_succ j) hl (high_mono _ hl)


namespace Block
variable (b : Block M k p j) (hc : Cons M ρ) (hv : ρ.v p = base j)
include b hc hv

theorem final_sub : ρ.v (offset p k) = base (j+1) := by
  rw [(hc _ (b.limit le_rfl)).2,vRhs,e1_of_col (b.acol le_rfl),e2_of_col (b.acol le_rfl),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA le_rfl,vOpt,hv,b.kids le_rfl,
    endpoint]
  have he : sumN (one :: (if p+span k < M.length then [p+span k] else []).map
      (bumpTerm M ρ (offset p k))) = one := by
    split
    · rename_i hl
      have hn : col M (p+span k) ≠ bump M (offset p k) := by
        rw [b.edge hl,bump]; simp
      rw [List.map_singleton,bumpTerm,if_neg hn]
      exact sumN_cons_zeros rfl (by simp)
    rfl
  rw [he,show omega one = wT by decide,add_base,sf_ot (base_ot _)]

theorem diagonal (hi : i < k) {x : T} (ho : isOT x = true) (ha : add (base j) (last x) = x)
    (he : ρ.v (offset p (i+1)) = x) :
    ρ.o (offset p i+2) = psi x z z := by
  have hl : offset p i+2 < M.length := by
    have := b.limit (show i+1 ≤ k from hi)
    unfold offset at *; omega
  have hp : par M 1 (offset p i+2) = some p := by
    rw [offset,Nat.add_assoc p]
    apply b.parOne (by omega) (by unfold span; omega)
    exact hl
  have hd : ρ.v (offset p i+2) = x := by
    rw [(hc _ hl).2,vRhs,e1_of_col (b.dcol hi),e2_of_col (b.dcol hi),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv,b.upgradeD hi]
    simp only [he,ha,sf_ot ho]
  rw [(hc _ hl).1,oRhs,hd,b.kidsD hi,List.map_nil,sumN_nil]
  exact sf_ot (tw_ot ho 1)

theorem advance (hi : i < k) (r : Nat) (he : ρ.v (offset p (i+1)) = tw (base (j+1)) r) :
    ρ.v (offset p i) = high r (j+1) := by
  have ha : add (base j) (last (tw (base (j+1)) r)) = tw (base (j+1)) r := by
    cases r with
    | zero => rw [tw,last_base,add_base]
    | succ r => exact absorb r j
  have hd : ρ.o (offset p i+2) = high r (j+1) :=
    b.diagonal hc hv hi (tw_ot (base_ot _) _) ha he
  have hl : offset p i+1 < M.length := by
    have := b.limit (show i+1 ≤ k from hi); unfold offset at *; omega
  have hs : Single (high r (j+1)) := ⟨high_ot _ _,⟨_,_,rfl⟩⟩
  rw [(hc _ (b.limit hi.le)).2,vRhs,e1_of_col (b.acol hi.le),e2_of_col (b.acol hi.le),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA hi.le,vOpt,hv,b.kids hi.le,
    if_pos hl,List.map_singleton,bumpTerm,if_pos (b.bumpA hi),b.kidsB hi,List.map_singleton,
    hd,sumN_single hs.1,high_fixed,sumN_one_cons_gt hs ((by decide : one < Om one).trans
      (high_gt _ _)),sumN_single hs.1,high_fixed,absorb,sf_ot hs.1]

theorem sub {r : Nat} (hi : i+r = k) : ρ.v (offset p i) = tw (base (j+1)) r := by
  induction r generalizing i with
  | zero =>
    rw [show i = k by omega]; exact b.final_sub hc hv
  | succ r ih => exact b.advance hc hv (by omega) r (ih (by omega))

theorem front (hk : 0 < k) : ρ.o (offset p 0) = high k (j+1) := by
  have hl : offset p 0+1 < M.length := by
    have := b.limit hk; unfold offset at *; omega
  rw [(hc _ (b.limit (Nat.zero_le k))).1,oRhs,b.sub hc hv (Nat.zero_add k),
    b.kids (Nat.zero_le k),if_pos hl,List.map_singleton,cnt,if_pos (b.bumpA hk),
    sumN_single rfl]
  exact sf_ot (high_ot _ _)

end Block


namespace Pattern
variable (h : Pattern M k m) (hc : Cons M ρ)
include h hc

theorem subscript (hj : j < m) : ρ.v (start k j) = base j := by
  induction j with
  | zero =>
    rw [(hc _ (h.block hj).root_lt).2,vRhs,e1_of_col (h.head hj),if_pos rfl]; rfl
  | succ j ih =>
    have hj' : j < m := by omega
    have b := h.block hj'
    have hp : par M 1 (start k (j+1)) = some (start k j) := by
      rw [start_succ]
      apply b.parOne (by unfold span; omega) le_rfl
      rw [← start_succ]; exact (h.block hj).root_lt
    rw [(hc _ (h.block hj).root_lt).2,vRhs,e1_of_col (h.head hj),e2_of_col (h.head hj),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,ih hj',h.edge hj]
    simp only [b.final_sub hc (ih hj'),last_base,add_base,sf_ot (base_ot _)]

omit hc in
theorem erase (hj : j < m) (hi : 0 < i) (hl : i < k) (τ : Valn) :
    cnt M τ (start k j) (offset (start k j) i) = z := by
  have b := h.block hj
  have hu : isUpg M (offset (start k j) i) = true := by
    cases i with
    | zero => omega
    | succ i => exact b.upgraded (by omega)
  have ht : topped M (offset (start k j) i) = true := by
    have he : offset (start k j) i+1 < M.length := by
      have := b.limit (show i+1 ≤ k from hl); unfold offset at *; omega
    rw [topped,b.kids hl.le,if_pos he]
    simp [b.bumpA hl]
  simp [cnt,hu,ht]

omit hc in
theorem first_cnt (hj : j < m) (hn : 0 < k ∨ j+1 = m) (τ : Valn) :
    cnt M τ (start k j) (offset (start k j) 0) = τ.o (offset (start k j) 0) := by
  have he : col M (offset (start k j) 0) ≠ bump M (start k j) := by
    rw [(h.block hj).acol (Nat.zero_le k),bump,e1_of_col (h.head hj)]; simp
  rw [cnt,if_neg he,if_neg (fun g => h.clearFirst hj hn g.1)]

theorem leaf (hj : j+1 = m) :
    ρ.o (offset (start k j) 0) = high k m := by
  have hj' : j < m := by omega
  have b := h.block hj'
  by_cases hk : 0 < k
  · rw [b.front hc (h.subscript hc hj') hk,hj]
  have he : ¬ offset (start k j) k + 1 < M.length := by
    rw [Block.endpoint,← start_succ,hj,h.len]; exact lt_irrefl _
  rw [show 0 = k by omega,(hc _ (b.limit le_rfl)).1,oRhs,
    b.final_sub hc (h.subscript hc hj'),b.kids le_rfl,if_neg he,List.map_nil,sumN_nil,hj]
  rw [show k = 0 by omega]; exact sf_ot (high_ot 0 m)

theorem bottom (hj : j+1 = m) : ρ.o (start k j) = out k m j := by
  have hj' : j < m := by omega
  have b := h.block hj'
  rw [(hc _ b.root_lt).1,oRhs,h.subscript hc hj',b.roots,List.range_succ_eq_map,
    List.map_cons,List.map_cons,h.first_cnt hj' (.inr hj),h.leaf hc hj]
  rw [sumN_cons_zeros (high_ot k m) ?_]
  · exact sf_ot (out_ot _ _ _)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hi
  by_cases he : i+1 < k
  · exact h.erase hj' (by omega) he ρ
  have hq : topped M (offset (start k j) k) = true := by
    rw [topped,b.kids le_rfl,Block.endpoint,← start_succ,h.len,hj,if_neg (lt_irrefl _)]
    rfl
  rw [show i.succ = k by omega]
  have hu : isUpg M (offset (start k j) k) = true := by
    simpa [show i+1 = k by omega] using b.upgraded this
  simp [cnt,hu,hq]

theorem tip (hj : j+1 < m) (he : ρ.o (start k (j+1)) = out k m (j+1)) :
    cnt M ρ (start k j) (offset (start k j) k) = out k m (j+1) := by
  have hj' : j < m := by omega
  have b := h.block hj'
  have h₁ : col M (offset (start k j) k) ≠ bump M (start k j) := by
    rw [b.acol le_rfl,bump,e1_of_col (h.head hj')]; simp
  have h₂ : col M (start k (j+1)) ≠ bump M (offset (start k j) k) := by
    rw [h.head hj,bump]; simp
  have hk : children M (offset (start k j) k) = [start k (j+1)] := by
    rw [b.kids le_rfl,Block.endpoint,← start_succ,if_pos (h.block hj).root_lt]
  have ht : topped M (offset (start k j) k) = false := by rw [topped,hk]; simp [h₂]
  rw [cnt,if_neg h₁,if_neg (by simp [ht]),(hc _ (b.limit le_rfl)).1,oRhs,
    b.final_sub hc (h.subscript hc hj'),hk,List.map_singleton,cnt,if_neg h₂,
    if_neg (fun g => h.clearRoot hj g.1),he,sumN_single (out_ot _ _ _)]
  exact compress k le_rfl hj


theorem ascend (hj : j+1 < m) (he : ρ.o (start k (j+1)) = out k m (j+1)) :
    ρ.o (start k j) = out k m j := by
  have hj' : j < m := by omega
  have b := h.block hj'
  have hv := h.subscript hc hj'
  rw [(hc _ b.root_lt).1,oRhs,hv,b.roots,List.range_succ,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,h.tip hc hj he]
  cases k with
  | zero =>
    rw [List.range_zero,List.map_nil,List.map_nil,List.nil_append,sumN_single (out_ot _ _ _)]
    exact compress 0 (Nat.le_succ _) hj
  | succ k =>
    have hs : sumN (((List.range (k+1)).map (offset (start (k+1) j))).map
        (cnt M ρ (start (k+1) j))) = high (k+1) (j+1) := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_cons,
        h.first_cnt hj' (.inl (by omega)),b.front hc hv (by omega)]
      apply sumN_cons_zeros (high_ot _ _)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact h.erase hj' (by omega) (Nat.succ_lt_succ (List.mem_range.mp hi)) ρ
    unfold sumN at hs ⊢
    rw [List.foldl_append,hs,List.foldl_cons,List.foldl_nil,
      sf_ot (isOT_add (high_ot _ _) (out_ot _ _ _))]
    exact combine _ hj

theorem evaluate_block {j : Nat} (hj : j < m) : ρ.o (start k j) = out k m j := by
  by_cases he : j+1 = m
  · exact h.bottom hc he
  exact h.ascend hc (by omega) (evaluate_block (j := j+1) (by omega))
termination_by m-j

end Pattern

theorem first (k : Nat) : First k := by
  constructor
  · rw [expanded]; rfl
  intro m
  have h := pattern k (m+1)
  refine ⟨h.atomic (by omega),fun τ hc => ?_⟩
  have he := h.evaluate_block hc (Nat.zero_lt_succ m)
  rw [start_zero] at he
  rw [term_succ,term_zero]; exact he

theorem exact_value (k n m : Nat) :
    evaluate (C k n (m+1)).1 = fs (evaluate (B k (n+1)).1) (natT (m+1)) := by
  rw [Markers.value]; exact formula (first k) _ _

theorem all_bounds (k n : Nat) : Remaining.At (B k (n+1)).1 :=
  bounds (first k) n

theorem descent (k n m : Nat) :
    evaluate (C k n m).1 < evaluate (B k (n+1)).1 := by
  rw [Markers.value]
  cases m with
  | zero =>
    rw [zero_step (first k)]
    cases n with
    | zero => rw [Markers.empty]; exact z_lt_psi _ _ _
    | succ n => rw [Markers.value]; exact grows k (Nat.lt_succ_self _)
  | succ m => rw [formula (first k)]; exact (valid _ _ _).2

theorem cofinal (k n : Nat) {x : T} (hx : isOT x = true)
    (hl : x < evaluate (B k (n+1)).1) (d : Nat) :
    ∃ m ≥ d, x < evaluate (C k n m).1 := by
  rw [Markers.value] at hl
  obtain ⟨u,hu⟩ := fs_cof_omega _ (seq_ot k (n+1)).1 (seq_cof _ _) _ hx hl
  refine ⟨max d u + 1,by omega,?_⟩
  rw [formula (first k)]
  exact hu.trans (term_mono k (n+1) (show u < max d u + 1 by omega))

#print axioms first
#print axioms exact_value
#print axioms all_bounds
#print axioms descent
#print axioms cofinal
end Ytosk.Inverse.Third

import Inverse.IndexSpur

/-! # Reading a tower with an extra summand at any of its levels -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k m l : Nat} {x y : T}


def History (M : Mat) (ρ : Valn) (p : Nat) (a : T) :=
  ∀ t ∈ ancL M p, isOT (ρ.v t) = true ∧ ρ.v t ≤ a

namespace Spur
variable (h : Spur M p r j n i l L ρ)
include h

theorem ancestors (hk : k ≤ n) (ht : t ∈ ancL M (r+k)) (he : entry M 1 t < j+1) :
    t = p ∨ t ∈ ancL M p := by
  induction k with
  | zero =>
    rw [Nat.add_zero,ancL_eq h.base,ancL_eq h.tag] at ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rw [e1_of_col h.mark] at he;omega
    exact List.mem_cons.mp ht
  | succ k ih =>
    rw [← Nat.add_assoc,ancL_eq (h.north hk)] at ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rw [e1_of_col (h.atCol k (by omega))] at he;omega
    exact ih (by omega) ht

theorem tip_sub (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (old : History M ρ p a) (hd : Placed 0 L) :
    isOT (ρ.v (r+n+1)) = true ∧ ρ.v (r+n+1) < add a (unit L) := by
  have hl := h.len
  have hu := h.low
  have hd' := h.depth
  rw [(hc _ (by omega : r+n+1 < M.length)).2,vRhs,e1_of_col h.tip,e2_of_col h.tip]
  by_cases hz : l = 0
  · rw [if_pos hz];exact ⟨rfl,(z_le _).trans_lt (unit_gt hd _)⟩
  rw [if_neg hz,if_pos rfl,upg,if_pos (.inr (.inr hl.symm))]
  have hh : isOT (vOpt ρ (par M 1 (r+n+1))) = true ∧ vOpt ρ (par M 1 (r+n+1)) ≤ a := by
    cases he : par M 1 (r+n+1) with
    | none => exact ⟨rfl,z_le _⟩
    | some t =>
      obtain ⟨ht,hlt,_⟩ := (par1_some_iff _ _ _).mp he
      rw [e1_of_col h.tip] at hlt
      rw [ancL_eq h.tip_parent] at ht
      have hx : t = p ∨ t ∈ ancL M p := by
        cases i with
        | zero =>
          rw [onRow,ancL_eq h.tag] at ht
          rcases List.mem_cons.mp ht with rfl|ht
          · rw [e1_of_col h.mark] at hlt;omega
          exact List.mem_cons.mp ht
        | succ i =>
          rw [onRow] at ht
          rcases List.mem_cons.mp ht with rfl|ht
          · rw [e1_of_col (h.atCol i (by omega))] at hlt;omega
          exact h.ancestors (by omega) ht (by omega)
      rcases hx with rfl|hx
      · rw [vOpt,hv];exact ⟨ha,le_rfl⟩
      exact old t hx
  have ho := isOT_add hh.1 (show isOT one = true from rfl)
  dsimp only
  rw [sf_ot ho]
  refine ⟨ho,lt_of_le_of_lt ?_ (Ytosk.add_lt_add_left a
    (show one < unit L from (hd.arg_small.1.outer hd.arg_small.2).pos))⟩
  rw [add_one_eq_succ hh.1,add_one_eq_succ ha]
  exact Ytosk.succ_le_of_lt (hh.2.trans_lt (lt_succ_self _))

theorem tip_value (hc : Cons M ρ) (hx : isOT x = true) (he : ρ.v (r+n+1) = x) :
    ρ.o (r+n+1) = Om x := by
  have := h.len
  rw [(hc _ (by omega : r+n+1 < M.length)).1,oRhs,he,children_last_nil (by omega),
    List.map_nil,sumN_nil]
  exact sf_ot (isOT_om.mpr hx)

theorem row_sum (hk : k ≤ n+1) :
    sumN ((children M (onRow p r k)).map (cnt M ρ (onRow p r k))) =
    sumN ((if k ≤ n then [ρ.o (r+k)] else []) ++ (if i = k then [ρ.o (r+n+1)] else [])) := by
  have hs : entry M 2 (r+n+1) = 0 := e2_of_col h.tip
  cases k with
  | zero =>
    have hz : ∀ u ∈ (starts (p+1+1) L).map (cnt M ρ (p+1)), u = z := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [cnt,if_pos (h.bump_at hv)]
    have hf : entry M 2 r = 0 := e2_of_col (h.atCol 0 (Nat.zero_le _))
    rw [onRow,h.tag_kids_eq,List.map_append,List.map_append,List.append_assoc,zero_prefix hz,
      List.map_singleton,Lift.clean hf,if_pos (Nat.zero_le _),Nat.add_zero]
    split <;> simp only [List.map_singleton,List.map_nil,Lift.clean hs,Nat.add_zero]
  | succ k =>
    rw [onRow,h.row_kids (by omega),List.map_append,Nat.add_assoc]
    by_cases he : k < n
    · rw [if_pos he,if_pos (show k+1 ≤ n from he),List.map_singleton,Lift.clean (e2_of_col (h.atCol (k+1) he))]
      split <;> simp only [List.map_singleton,List.map_nil,Lift.clean hs]
    rw [if_neg he,if_neg (by omega : ¬k+1 ≤ n)]
    split <;> simp only [List.map_singleton,List.map_nil,Lift.clean hs]


variable (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) (hd : Placed 0 L)
    (es : add a (unit L) = s)
include hc hv ha hd es

theorem node_read (hk : k ≤ n+1) :
    ρ.o (onRow p r k) = sf (psi s
      (sumN ((if k ≤ n then [ρ.o (r+k)] else []) ++ (if i = k then [ρ.o (r+n+1)] else []))) z) := by
  have hv' : ρ.v (onRow p r k) = s := by
    cases k with
    | zero => exact (h.subscript hc hv ha hd).trans es
    | succ k => exact (h.rail_subscript hc hv ha hd (by omega : k ≤ n)).trans es
  have hl : onRow p r k < M.length := by
    have := h.start
    have := h.len
    cases k <;> rw [onRow] <;> omega
  rw [(hc _ hl).1,oRhs,hv',h.row_sum hk]

theorem beyond (hx : Below s x) (hk : i < k) (he : k+m = n+1) :
    ρ.o (onRow p r k) = tower s z (m+1) := by
  have hs : isOT s = true := es ▸ isOT_add ha (single hd).1
  induction m generalizing k with
  | zero =>
    rw [h.node_read hc hv ha hd es (by omega),if_neg (by omega),if_neg hk.ne,
      List.append_nil,sumN_nil]
    exact sf_ot (tw_ot hs 1)
  | succ m ih =>
    have hh : ρ.o (r+k) = tower s z (m+1) := ih (k := k+1) (by omega) (by omega)
    have ho : isOT (tower s z (m+1+1)) = true := isOT_arg (hx.tower_gap m).ot
    rw [h.node_read hc hv ha hd es (by omega),if_pos (by omega),if_neg hk.ne,
      List.append_nil,hh,sumN_single (isOT_arg ho)]
    exact sf_ot ho

theorem fork_value (hx : Below s x) (he : ρ.v (r+n+1) = x) :
    ρ.o (onRow p r i) = psi s (tipArg s x (n+1-i)) z := by
  have hd' := h.depth
  have ht := (isOT_psi_iff.mp (hx.tip_gap (n+1-i)).1.ot).2.1
  have ho := (isOT_psi_iff.mp ht).2.1
  rw [h.node_read hc hv ha hd es hd',if_pos rfl,h.tip_value hc hx.xot he,sumN_snoc]
  have hh : sumN (if i ≤ n then [ρ.o (r+i)] else []) = tower s z (n+1-i) := by
    split
    · have hu : ρ.o (r+i) = tower s z (n+1-i) := by
        rw [show n+1-i = n-i+1 by omega]
        exact h.beyond hc hv ha hd es hx (by omega : i < i+1) (by omega)
      rw [hu];exact sumN_single (isOT_app_left ho)
    rw [show n+1-i = 0 by omega];rfl
  unfold tipArg at ho
  rw [hh,add_eq_app ho,sf_ot ho]
  exact sf_ot ht

theorem mark_value (hx : Below s x) (he : ρ.v (r+n+1) = x) :
    ρ.o (p+1) = tower s (tipArg s x (n+1-i)) (i+1) := by
  suffices ∀ m k, k+m = i → ρ.o (onRow p r k) = tower s (tipArg s x (n+1-i)) (m+1)
    from this i 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk;rw [show k = i by omega];exact h.fork_value hc hv ha hd es hx he
  | succ m ih =>
    intro k hk
    have := h.depth
    have ht := (isOT_psi_iff.mp (hx.rung (n+1-i) (m+1)).ot).2.1
    have hh : ρ.o (r+k) = tower s (tipArg s x (n+1-i)) (m+1) := ih (k+1) (by omega)
    rw [h.node_read hc hv ha hd es (by omega),if_pos (by omega),if_neg (by omega),
      List.append_nil,hh,sumN_single (isOT_arg ht)]
    exact sf_ot ht

theorem value (hx : Below s x) (he : ρ.v (r+n+1) = x) :
    ρ.o p = psi a (psi s (tower s (tipArg s x (n+1-i)) i) z) z := by
  have hi := h.start
  have hl := h.len
  have hg := hx.rung (n+1-i) i
  have hf : col M r = (j*2+2,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have ht : topped M (p+1) = false := by
    rw [topped,h.tag_kids_eq]
    by_cases hz : i = 0 <;> simp [hz,hf,bump,h.tip]
  rw [(hc _ (by omega : p < M.length)).1,oRhs,hv,h.roots,List.map_singleton,cnt,
    if_neg (by rw [h.mark,bump,e1_of_col h.root];simp),if_neg (by simp [ht]),
    h.mark_value hc hv ha hd es hx he,tower,sumN_single (isOT_arg hg.ot)]
  exact sf_ot (hg.valid ha)

end Spur
#print axioms Spur.value
end Ytosk.Inverse.Index


import Inverse.IndexFrameValue

/-! # Traversing a horizontal row back to the place where a marker is replayed -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

open Locate Sibling
variable {k l r : Nat} {x : T} {c : Cursor}

theorem pivot_of_copy {u : Nat × Nat × Nat} (hc : c.Valid) (he : c.top = M)
    (hs : c.size = P.length) (hm : Principal.standard M) (hh : Copy M P r d j) (hv : col M r = u) :
    c.pivot = P ++ [(u.1+d,u.2.1+j,u.2.2)] := by
  have hl := hh.pos
  rw [stream_eq (n := 2) hc he (by rw [hs];exact (hh.after (by omega : 0 < P.length-r)).1),hs]
  exact (hh.first hm hv).1

theorem pivot_row (hd : 0 < d) (hcurs : c.Valid) (htop : c.top = P ++ [(d,l+1,0)])
    (hs : c.size = P.length) (hm : Principal.standard (P ++ [(d,l+1,0)])) :
    c.pivot = P ++ [(d,l,0)] := by

  let N := P ++ [(d,l+1,0)]
  have h : SInvX N := (sInvX_std' hm.1).resolve_left hm.2
  have hc : col N P.length = (d,l+1,0) := Blocks.col_right _ [(d,l+1,0)] 0
  obtain ⟨q,hq⟩ := par1_exists h.e00 h.r01 (by rw [e1_of_col hc]; omega : 0 < entry N 1 P.length)
  have hv := Levels.pred_level h hq
  rw [e1_of_col hc] at hv
  have he := anc0_e0_lt (anc0_of_par N 1 q P.length hq) (par_lt _ _ _ _ hq).ne
  rw [e0_of_col hc] at he
  have hh : Copy N P q (d-entry N 0 q) 0 := copy (Sibling.row _ _) hq hd rfl rfl
  have hz : entry N 2 q = 0 := by
    by_cases hem : entry N 2 q = 0
    · exact hem
    have := h.z2 q
    obtain ⟨j,hj,hji⟩ := anc0_child (anc0_of_par _ _ _ _ hq) (par_lt _ _ _ _ hq).ne
    have hl := par1_between hq _ hji (par_lt _ _ _ _ hj)
    rw [e1_of_col hc] at hl
    have hn := h.loc.2.1 q j (by omega)
      (mem_children_iff.mpr ⟨hji.le.trans_lt (by simp [N]),hj⟩)
    omega
  have hl : col N q = (entry N 0 q,l,0) := by
    rw [col_eq_entries,hz,show entry N 1 q = l by omega]
  simpa [Nat.add_sub_of_le he.le] using pivot_of_copy hcurs (show c.top = N from htop) hs hm hh hl


theorem pivot_depth (hi : i < n) (hc : c.Valid)
    (htop : c.top = P ++ rail d j n ++ [(d+i+1,0,0)])
    (hs : c.size = (P ++ rail d j n).length)
    (hm : Principal.standard (P ++ rail d j n ++ [(d+i+1,0,0)])) :
    c.pivot = P ++ rail d j n ++ [(d+i,j,0)] := by

  let M := P ++ rail d j n
  let N := M ++ [(d+i+1,0,0)]
  have hl : M.length = P.length+n := by simp [M]
  have hv : col N M.length = (d+i+1,0,0) := Blocks.col_right _ [(d+i+1,0,0)] 0
  have hh (k : Nat) (hk : k < n) : col N (P.length+k) = (d+k,j,0) := by
    rw [← col_take _ (by omega : P.length+k < M.length),show N.take M.length = M from List.take_left,
        show M = P ++ rail d j n from rfl]
    rw [Blocks.col_right];exact rail_col hk
  have hp : par N 0 M.length = some (P.length+i) := by
    rw [par0_spec,e0_of_col hv,e0_of_col (hh _ hi)]
    refine ⟨by omega,by omega,?_⟩
    intro k hk hk'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : P.length ≤ k)
    rw [e0_of_col (hh k (by omega))];omega
  have he : Copy N M (P.length+i) 0 0 := copy (Sibling.row _ _) hp (by simp) rfl rfl
  exact pivot_of_copy hc htop hs hm he (hh i hi)

theorem live_last (P : Mat) (d l : Nat) (hd : 0 < d) : live (P ++ [(d,l,0)]) := by
  have he : col (P ++ [(d,l,0)]) P.length = (d,l,0) := Blocks.col_right _ _ 0
  rw [live,List.length_append,List.length_singleton,Nat.add_sub_cancel,he]
  simp;omega

theorem lower_search (hd : 0 < d)
    (hu : ∀ t ≤ l, Principal.standard (P ++ [(d,t,0)]) → x < evaluate (P ++ [(d,t,0)]))
    (hc : c.Valid) (he : c.top = P ++ [(d,l,0)]) (hs : c.size = P.length)
    (hm : Principal.standard (P ++ [(d,l,0)]))
    (next : ∀ u : Cursor, u.Valid → u.top = P ++ [(d,0,0)] → u.size = P.length →
      Principal.standard (P ++ [(d,0,0)]) → Visit (compareTerm x) u N) :
    Visit (compareTerm x) c N := by
  induction l generalizing c with
  | zero => exact next _ hc he hs hm
  | succ l ih =>
    have ht := pivot_row hd hc he hs hm
    have hv : Principal.standard (P ++ [(d,l,0)]) := ht ▸ hc.pivot_std
    have hl : Locate.live c.pivot := by
      rw [ht];exact live_last _ _ _ hd
    exact .left (gt_test (by rw [ht];exact hu _ (by omega) hv)) hl
      (ih (fun t h => hu t (by omega)) (hc.left hl) ht hs hv)

theorem across (hd : 0 < d) (hi : i ≤ n)
    (hu : ∀ q ≤ n, ∀ t ≤ j, Principal.standard (P ++ rail d j n ++ [(d+q,t,0)]) →
      x < evaluate (P ++ rail d j n ++ [(d+q,t,0)]))
    (hc : c.Valid) (he : c.top = P ++ rail d j n ++ [(d+i,j,0)])
    (hs : c.size = (P ++ rail d j n).length)
    (hm : Principal.standard (P ++ rail d j n ++ [(d+i,j,0)]))
    (next : ∀ u : Cursor, u.Valid → u.top = P ++ rail d j n ++ [(d,0,0)] →
      u.size = (P ++ rail d j n).length → Visit (compareTerm x) u N) :
    Visit (compareTerm x) c N := by
  induction i generalizing c with
  | zero => exact lower_search hd (hu 0 hi) hc he hs hm (fun u h h' h'' _ => next u h h' h'')
  | succ i ih =>
    apply lower_search (by omega) (hu _ hi) hc he hs hm
    intro u hv ht hs' hm'
    have hp := pivot_depth hi hv ht hs' hm'
    have hu' : Principal.standard (P ++ rail d j n ++ [(d+i,j,0)]) := hp ▸ hv.pivot_std
    have hl : Locate.live u.pivot := by
      rw [hp];exact live_last _ _ _ (by omega)
    exact .left (gt_test (by rw [hp];exact hu _ (by omega) _ le_rfl hu')) hl
      (ih (by omega) (hv.left hl) hp hs' hu')


theorem scan_tag {A U : Mat} {c : Cursor} {x : T} (hc : c.Valid)
    (he : (expand c.top 2).take (A ++ U).length = A ++ U)
    (hs : A.length ≤ c.size) (hl : c.size < (A ++ U).length)
    (hv : evaluate (A ++ U) = x)
    (hu : ∀ i, 0 < i → i < U.length → Principal.standard (A ++ U.take i) →
       evaluate (A ++ U.take i) < x) :
    Visit (compareTerm x) c (A ++ U) := by
  have hm : (A ++ U).length ≤ (expand c.top 2).length := by
    have hh := congrArg List.length he
    rw [List.length_take] at hh;omega
  have hp : c.pivot = (A ++ U).take (c.size+1) := by
    calc
      _ = (expand c.top 2).take (c.size+1) := stream_eq hc rfl (hl.trans_le hm)
      _ = ((expand c.top 2).take (A ++ U).length).take (c.size+1) := by
        rw [List.take_take,min_eq_left hl]
      _ = _ := by rw [he]
  rcases (show c.size+1 ≤ (A ++ U).length from hl).eq_or_lt with h|h
  · rw [h,List.take_length] at hp
    rw [← hp];exact .here (by rw [compareTerm,hp,if_pos hv])
  refine .right (lt_test ?_) (scan_tag hc.right.1 he (by change A.length ≤ c.size+1;omega) h hv hu)
  have hh := hc.pivot_std
  rw [List.length_append] at h
  rw [List.take_append,List.take_of_length_le (by omega)] at hp
  rw [hp] at hh ⊢
  exact hu _ (by omega) (by omega) hh
termination_by (A ++ U).length-c.size
decreasing_by change _ - (c.size+1) < _;omega

theorem replay_search {U A : Mat} (ha : P = A ++ U) (hd : 0 < d)
    (h₀ : col U 0 = (d,k,1)) (ht : 0 < U.length)
    (hh : ∀ i, 0 < i → i < U.length → d < entry U 0 i)
    (htop : Trace 0 (P ++ rail (d+1) k (n+1)))
    (hb : evaluate (P ++ rail (d+1) k n) < x)
    (hu : ∀ q ≤ n, ∀ t ≤ k, Principal.standard (P ++ rail (d+1) k n ++ [(d+1+q,t,0)]) →
      x < evaluate (P ++ rail (d+1) k n ++ [(d+1+q,t,0)]))
    (hv : evaluate (P ++ rail (d+1) k n ++ U) = x)
    (hl : ∀ i, 0 < i → i < U.length → Principal.standard (P ++ rail (d+1) k n ++ U.take i) →
       evaluate (P ++ rail (d+1) k n ++ U.take i) < x) :
    Found (compareTerm x) (P ++ rail (d+1) k n ++ U) := by
  let B := P ++ rail (d+1) k n
  let v := (d+1+n,k,0)
  have hf : Trace 0 (B ++ [v]) := by
    rw [rail_append,← List.append_assoc] at htop;exact htop
  have hs := hf.line.last.1
  apply enter hf.found _ (hu _ le_rfl _ le_rfl hs) (live_last _ _ _ (by omega))
  · intro c hc he hsize
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hsize
    refine across (by omega) le_rfl hu hc he hsize hs ?_
    intro u hvalid hu' hsz
    refine scan_tag (A := B) (U := U) hvalid ?_ hsz.symm.le (by rw [List.length_append,hsz];exact Nat.lt_add_of_pos_right ht) hv hl
    let R := rail (d+1) k n
    have hg := twice (A := A) (M := U ++ R)
      (by rw [← col_take _ ht,List.take_left,h₀] : col (U ++ R) 0 = (d,k,1))
      (by simp;omega) (by
        intro t ht' ht''
        by_cases hi : t < U.length
        · rw [← entry_take _ _ hi,List.take_left];exact hh _ ht' hi
        obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
        rw [Blocks.ent_right]
        exact greater (by rw [List.length_append] at ht'';exact Nat.lt_of_add_lt_add_left ht''))
    rw [← List.append_assoc,← List.append_assoc] at hg
    unfold B
    rw [hu',ha,hg,List.take_left]
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  change evaluate _ < x
  apply lt_of_le_of_lt _ hb
  rcases (show i ≤ B.length by omega).eq_or_lt with he|he
  · rw [he,List.take_left]
  have h := hf.line.lt he (by simp)
  rw [List.take_left] at h;exact h.le

#print axioms replay_search
end Ytosk.Inverse.Index


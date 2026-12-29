import Inverse.VaultReturnBalanceShape

/-! # Transfer the entire bump weight to the source of the last copy -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Cut.BumpAt
variable {V U : T}

theorem shifted_sum_le {A B : List Nat} {F G : Nat → T} {P : List T}
    (eq : ∃ R, B = A.map (· + d) ++ R)
    (l : ∀ k ∈ A, isOT (F k) = true)
    (r : ∀ k ∈ B, isOT (G k) = true)
    (le : ∀ k ∈ A, F k ≤ G (k+d)) (good : ∀ e ∈ P, isOT e = true) :
    sumN (P ++ A.map F) ≤ sumN (P ++ B.map G) := by
  obtain ⟨R,rfl⟩ := eq
  rw [List.forall_mem_append,List.forall_mem_map] at r
  rw [List.map_append,List.map_map,← List.append_assoc]
  have go : ∀ t ∈ P ++ A.map (G ∘ (· + d)), isOT t = true :=
    List.forall_mem_append.mpr ⟨good,List.forall_mem_map.mpr r.1⟩
  refine le_trans (sumN_le2 ?_ (List.forall_mem_append.mpr ⟨good,List.forall_mem_map.mpr l⟩) go)
    (le_sumN_append _ _ go (List.forall_mem_map.mpr r.2))
  clear good go
  induction P with
  | nil => exact forall2_map_le le
  | cons a P ih => exact .cons le_rfl ih

namespace Broad.LowFrame
variable (f : Broad.LowFrame M p n rk x b a r u m)
    (before : x < i) (il : i+u < M.length)
    (map : BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
include f before il map

theorem source_bumps (hs : standard M) (hv : Prior M) :
    bumps (M.take (i+u)) (i+m) = (children (M.take (x+u)) (x+m)).map (· + (i-x)) := by
  have := f.len
  have := f.size
  have := f.inside
  have pos := (mem_children f.left).1
  have ml : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have eq := map.kids _ pos ml
  rw [show i+m = x+m+(i-x) by omega]
  unfold bumps
  rw [eq,List.filter_eq_self]
  intro j hj
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
  have hb := mem_bumps.mp (show c ∈ bumps (M.take (x+u)) (x+m) by rw [(f.common hs hv).1];exact hc)
  exact decide_eq_true (map.bump _ pos ml _ hc hb.2)

theorem source_child (hs : standard M) (hv : Prior M)
    (hc : c ∈ children (M.take (x+u)) (x+m))
    (hk : k ∈ children (M.take (x+u)) c) :
    Under M (i+m) (c+(i-x)) ∧ k+(i-x) ∈ children M (c+(i-x)) := by
  have := f.inside
  have := (mem_children hc).1
  have cell := mem_bumps.mp (show c+(i-x) ∈ bumps (M.take (i+u)) (i+m) by
    rw [f.source_bumps before il map hs hv];exact List.mem_map_of_mem hc)
  have mem : k+(i-x) ∈ children (M.take (i+u)) (c+(i-x)) := by
    rw [map.kids _ (by omega) (mem_children hc).2];exact List.mem_map_of_mem hk
  obtain ⟨ch,sh⟩ := cell
  rw [children_take,List.mem_filter] at ch mem
  rw [col_take M (of_decide_eq_true ch.2),bump_take M (by omega)] at sh
  exact ⟨⟨ch.1,sh⟩,mem.1⟩

theorem source_weight (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (bal : BumpBalance M x b a u m)
    (pos : entry M 1 (i+m) ≠ 0) (bot : entry M 2 (i+m) ≠ 0)
    (sm : rk false (i+m) < rk true n)
    (le : ∀ c ∈ children (M.take (x+u)) (x+m), ∀ k ∈ children (M.take (x+u)) c,
      (valuation (M.take b)).o k ≤ (valuation M).o (k+(i-x))) :
    weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (i+m)) := by
  have := f.inside
  have := f.len
  have := f.size
  have rank := ((h.rank _ (by omega : i+m < M.length)).2.2 pos).2.2 bot
  have hL := (hv _ f.size).1.1
  have st := Sibling.take (i:=b) H.std
  have pl : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hk => single_o (consistent st.1 st.2) hL (mem_children hk).2)
  have pr : Pieces (RowsAt M (i+m)) :=
    pieces_iff.mpr (fun c hc hb k hk =>
      ⟨h.out _ (mem_children hk).2 ((rank _ hc hb _ hk).trans sm),o_psi_form h.cons (mem_children hk).2⟩)
  have parts {N : Mat} {j : Nat} (p' : Pieces (RowsAt N j)) :
      ∀ c ∈ bumps N j, isOT (term N c) = true := fun c hc =>
    (p'.terms _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=power)
      (List.mem_map_of_mem (f:=fun c => (children N c).map (valuation N).o) hc)))).1
  unfold weight
  apply omega_le_omegaO (isOT_sumN _ (fun _ he => (pl.terms _ he).1))
    (isOT_sumN _ (fun _ he => (pr.terms _ he).1))
  change sumN ([one] ++ (RowsAt (M.take b) (x+m)).map power) ≤
    sumN ([one] ++ (RowsAt M (i+m)).map power)
  rw [RowsAt,RowsAt,blocks,blocks,List.map_map,List.map_map]
  apply shifted_sum_le (d:=i-x) _ (parts pl) (parts pr) _ (by simp [isOT_one])
  · obtain ⟨R,er⟩ := bumps_extend (by omega : i+m < i+u) M
    rw [f.source_bumps before il map H.std hv,← bal.all] at er
    exact ⟨R,er⟩
  intro c hc
  have hc' := hc
  rw [bal.all] at hc'
  have := (mem_children hc').1
  have cl := (mem_children hc').2
  have eq : children (M.take b) c = children (M.take (x+u)) c := by
    rw [children_take,children_take]
    apply List.filter_congr
    intro k hk
    have : k < x+u := lt_of_not_ge fun ge => (bal.closed _ hc').1
      (anc_between (anc0_of_child hk) _ (by rw [List.length_take] at cl;omega) ge)
    simp [this,this.trans f.len]
  have right : ∃ R, children M (c+(i-x)) = (children (M.take b) c).map (· + (i-x)) ++ R := by
    rw [eq,← map.kids _ (by omega) cl,children_take]
    exact ⟨_,AT0.filter_lt_split _ _ (children_sorted M _)⟩
  have under := mem_bumps.mp (show c+(i-x) ∈ bumps M (i+m) by
    obtain ⟨R,er⟩ := bumps_extend (by omega : i+m < i+u) M
    rw [er,f.source_bumps before il map H.std hv]
    exact List.mem_append_left _ (List.mem_map_of_mem hc'))
  have left := fun k (hk : k ∈ children (M.take b) c) => hL.ot_o _ (mem_children hk).2
  have rt := fun k (hk : k ∈ children M (c+(i-x))) =>
    h.out _ (mem_children hk).2 ((rank _ under.1 under.2 _ hk).trans sm)
  apply omega_le_omega (isOT_sumN _ (List.forall_mem_map.mpr left))
    (isOT_sumN _ (List.forall_mem_map.mpr rt))
  apply shifted_sum_le (P:=[]) right left rt _ (by simp)
  rw [eq];exact le _ hc'
end Broad.LowFrame


#print axioms Broad.LowFrame.source_child
#print axioms Broad.LowFrame.source_weight
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

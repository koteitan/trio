import Inverse.LinkCell

/-! # The smaller subscript advances once per copied pair of markers -/
namespace Ytosk.Inverse.Index
open T Groups Markers Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

namespace LinkCell
variable {m t q : Nat} {ρ : Valn}


def chunk (j n : Nat) (L K : List (Mat × T)) :=
  block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K

def runs (j n : Nat) (L K : List (Mat × T)) (m : Nat) :=
  (List.range m).flatMap fun i => chunk (j+i) n L K

theorem runs_next (j n : Nat) (L K : List (Mat × T)) (m : Nat) :
    runs j n L K (m+1) = chunk j n L K ++ runs (j+1) n L K m := by
  simp [runs,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem join (h : Twin N (j+1) (add a (unit K)) (add a (unit L)) b)
    (hd : Placed 0 L) (hk : Placed 0 K) (hl : unit K < unit L)
    (g : Gap (add a (unit L)) (tower (add a (unit L)) (Om (add a (unit K))) n))
    (hb : tower (add a (unit L)) (Om (add a (unit K))) n < b) :
    Twin (chunk j n L K ++ N) j a (add a (unit L)) b := by
  have hf := Twin.mixed hd hk a j n
  have hl' : 1 < (chunk j n L K).length := hf.len
  refine ⟨by rw [List.length_append];omega,?_,?_,?_,hf.lt,?_⟩
  · rw [← col_take _ (by omega : 0 < (chunk j n L K).length),List.take_left];exact hf.root
  · rw [← col_take _ hl',List.take_left];exact hf.next
  · intro i hi hi'
    rw [List.length_append] at hi'
    by_cases hq : i < (chunk j n L K).length
    · rw [← entry_take _ _ hq,List.take_left];exact hf.later hi hq
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hq)
    rw [Blocks.ent_right]
    cases i with
    | zero => rw [e0_of_col h.root];omega
    | succ i => exact (by omega : j*2 < (j+1)*2).trans (h.later (by omega) (by omega))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc] at he
  have hh : M = P ++ block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K ++ N := by
    simpa only [chunk,List.append_assoc] using he
  obtain ⟨r,t,u⟩ := make_cell hh h hd.1 hk.1 hc
  refine u.value hc hv ha hd hk rfl rfl g (Ytosk.add_lt_add_left a hl) hg hb ?_
  exact h.value hh hc (u.advance hc hv ha hk) (isOT_add ha (single hk).1) hg

theorem shift (hk : Placed 0 K) (hd : Placed 0 L) (hl : unit K < unit L) (a : T) :
    add (add a (unit K)) (unit L) = add a (unit L) := by
  obtain ⟨u,v,he⟩ := (single hk).2
  obtain ⟨w,y,hf⟩ := (single hd).2
  rw [add_assoc',he,hf,add_psi_psi,if_pos (by rwa [← he,← hf])]

theorem below (hk : Placed 0 K) (hd : Placed 0 L) (hl : unit K < unit L) (m : Nat) :
    base K m < unit L := by
  obtain ⟨u,v,he⟩ := (single hk).2
  obtain ⟨w,y,hf⟩ := (single hd).2
  rw [he,hf,psi_lt_psi_z_iff] at hl
  unfold base
  rw [he,hf]
  cases m with
  | zero => exact z_lt_psi _ _ _
  | succ => exact psi_lt_psi_z_iff.mpr hl

theorem advance_base (hk : Placed 0 K) (a : T) (m : Nat) :
    add (add a (unit K)) (base K m) = add a (base K (m+1)) := by
  rw [add_assoc']
  obtain ⟨u,v,he⟩ := (single hk).2
  cases m with
  | zero => simp [base,mulT]
  | succ m =>
    rw [base,base,he]
    change add a (add (psi u v z) (psi u v _)) = add a (psi u v _)
    rw [add_psi_psi,if_neg (by exact lt_irrefl' _)]
    rfl

theorem read (hd : Placed 0 L) (hk : Placed 0 K) (hl : unit K < unit L)
    (ha : isOT a = true) (hs : isOT (F 0 (add a (unit L))) = true) (hh : add a (unit L) < E0)
    (j n m : Nat) :
    Twin (runs j n L K (m+1)) j a (add a (unit L))
      (tower (add a (unit L)) (Om (add a (base K (m+1)))) n) := by
  induction m generalizing j a with
  | zero =>
    rw [runs_next,show runs _ _ _ _ 0 = [] from rfl,List.append_nil]
    simpa [base,mulT,chunk] using Twin.mixed hd hk a j n
  | succ m ih =>
    have ht := shift hk hd hl a
    have hr := ih (isOT_add ha (single hk).1) (by rwa [ht]) (by rwa [ht]) (j+1)
    rw [ht,advance_base hk] at hr
    have hx := Ytosk.add_lt_add_left a hl
    have hg := gap hs hh (isOT_add ha (single hk).1) ((z_le a).trans_lt (unit_gt hk a)) hx
    rw [runs_next]
    apply join hr hd hk hl (hg.iterate (psi_lt_psi.mpr (.inl hx)) n)
    have hu : unit K < base K (m+2) := by
      simpa [base,mulT] using Layers.mono hk (by omega : 1 < m+2)
    exact tower_rise (psi_lt_psi.mpr (.inl (Ytosk.add_lt_add_left _ hu))) n


#print axioms join
#print axioms read
end LinkCell
end Ytosk.Inverse.Index

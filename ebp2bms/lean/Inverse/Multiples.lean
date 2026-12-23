import Inverse.Cofinal

/-! The first block of multiples above the two-row interval.
At psi_0(Omega_omega + 1) the BM4 expansions agree exactly with Ytosk's
fundamental sequence for every copy count. -/

namespace Ytosk.Inverse.Multiples
open Witness T

def peak : Mat := [(0,0,0),(1,1,1),(1,0,0)]
def x : T := readTerm high.1
def limit : T := psi z (app (psi wT z z) one) z
def blocks (n : Nat) : Mat := expand peak n

theorem peak_std : Std peak := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 3 (by decide)
  exact std_take (Std.exp 2 h4) 3 (by decide)

theorem peak_eval : evaluate peak = limit := by decide

theorem blocks_append (n : Nat) : blocks (n+1) = blocks n ++ highM.1 := by
  change (List.range (n+1)).flatMap (fun a => [(0+a*0,0+a*0,0),(1+a*0,1+a*0,1)]) =
    (List.range n).flatMap (fun a => [(0+a*0,0+a*0,0),(1+a*0,1+a*0,1)]) ++ _
  rw [List.range_succ, List.flatMap_append]
  simp
  rfl

theorem len (n : Nat) : (blocks n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_append, List.length_append, ih, show highM.1.length = 2 by rfl]; omega

theorem cols {n i : Nat} (hi : i < 2*n) : col (blocks n) i =
    if i % 2 = 0 then (0,0,0) else (1,1,1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks_append, col, List.getD_eq_getElem?_getD]
    by_cases h : i < 2*n
    · rw [List.getElem?_append_left (by rw [len]; exact h)]
      simpa [col, List.getD_eq_getElem?_getD] using ih h
    rw [List.getElem?_append_right (by rw [len]; omega), len]
    rcases show i = 2*n ∨ i = 2*n+1 by omega with he | he
    · rw [if_pos (by omega), show i - 2*n = 0 by omega]; rfl
    · rw [if_neg (by omega), show i - 2*n = 1 by omega]; rfl

theorem parent {n i : Nat} (hi : i < 2*n) (ho : i % 2 = 1) :
    par (blocks n) 0 i = some (i-1) ∧ par (blocks n) 1 i = some (i-1) := by
  have hi' := cols hi
  have hp := cols (n := n) (i := i-1) (by omega)
  rw [if_neg (by omega)] at hi'
  rw [if_pos (by omega)] at hp
  have h0 : par (blocks n) 0 i = some (i-1) := by
    apply (par0_spec _).mpr
    exact ⟨by omega, by
      change (col _ _).1 < (col _ _).1
      rw [hp, hi']; decide, fun j h h' => by omega⟩
  refine ⟨h0, ?_⟩
  rw [par, h0, climb]
  rw [if_pos (by
    change decide ((col _ _).2.1 < (col _ _).2.1) = true
    rw [hp, hi']; decide)]

theorem child {n i : Nat} (hi : i < 2*n) :
    children (blocks n) i = if i % 2 = 0 then [i+1] else [] := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (by split <;> simp)
  intro j
  rw [mem_children_iff, len]
  constructor
  · rintro ⟨hj, hp⟩
    have ho : j % 2 = 1 := by
      have hu := ((par0_spec _).mp hp).2.1
      change _ < (col (blocks n) j).1 at hu
      by_contra hn
      rw [cols hj, if_pos (by omega)] at hu; exact Nat.not_lt_zero _ hu
    rw [(parent hj ho).1] at hp
    have := Option.some.inj hp
    rw [if_pos (by omega), List.mem_singleton]; omega
  · split
    · rename_i he
      rintro h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by omega, by simpa using (parent (n := n) (i := i+1) (by omega) (by omega)).1⟩
    · simp


theorem each_root {n : Nat} {ρ : Valn} (hc : Cons (blocks n) ρ)
    {i : Nat} (hi : i < 2*n) (he : i % 2 = 0) : ρ.o i = x := by
  have hj : i+1 < 2*n := by omega
  have ho : (i+1) % 2 = 1 := by omega
  have h0 := cols hi
  have h1 := cols hj
  rw [if_pos he] at h0
  rw [if_neg (by omega)] at h1
  have e0 : entry (blocks n) 0 i = 0 := congrArg Prod.fst h0
  have e1 : entry (blocks n) 1 i = 0 := congrArg (fun c => c.2.1) h0
  have e2 : entry (blocks n) 1 (i+1) = 1 := congrArg (fun c => c.2.1) h1
  have e3 : entry (blocks n) 2 (i+1) = 1 := congrArg (fun c => c.2.2) h1
  have hu (k : Nat) (hk : k < (blocks n).length) : upg (blocks n) k = none := by
    rw [len] at hk
    unfold upg
    rw [if_pos]
    change (col (blocks n) k).2.1 = 0 ∨ (col (blocks n) k).2.2 = 1 ∨ _
    rw [cols hk]; split <;> simp
  have hn : isUpg (blocks n) (i+1) = false := by
    simp only [isUpg, List.any_eq_false, List.mem_range]
    intro k hk
    simp [hu k hk]
  obtain ⟨oi, vi⟩ := hc i (by rw [len]; exact hi)
  obtain ⟨oj, vj⟩ := hc (i+1) (by rw [len]; exact hj)
  rw [vRhs, if_pos e1] at vi
  rw [vRhs, if_neg (by omega), if_neg (by omega), (parent hj ho).2, Nat.add_sub_cancel,
    vOpt, vi, child hj, if_neg (by omega)] at vj
  rw [oRhs, vj, child hj, if_neg (by omega)] at oj
  rw [oRhs, vi, child hi, if_pos he, List.map_singleton, cnt, hn, h1, bump, e0, e1] at oi
  rw [if_neg (by decide), if_neg (by simp), oj] at oi
  rw [oi]
  simp only [List.map_nil]
  decide +kernel

theorem roots_eq (n : Nat) : roots (blocks n) = (List.range n).map (fun i => 2*i) := by
  apply eq_of_sorted_mem _ _ (roots_sorted _)
  · exact List.Pairwise.map _ (fun i j h => by omega) List.pairwise_lt_range
  intro i
  rw [mem_roots, len, List.mem_map]
  constructor
  · rintro ⟨hi, hc⟩
    rw [cols hi] at hc
    split at hc
    · exact ⟨i/2, List.mem_range.mpr (by omega), by omega⟩
    · contradiction
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨by omega, by rw [cols (by omega), if_pos (by omega)]⟩

theorem blocks_eval (n : Nat) : evaluate (blocks n) = mulT x n := by
  obtain ⟨ρ, _, hc, _, e⟩ := evaluate_val (M := blocks n) (.exp n peak_std)
    (expand_ne_SRO peak_std n)
  have ho : ∀ i ∈ roots (blocks n), ρ.o i = x := by
    rw [roots_eq]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    exact each_root hc (by omega) (by omega)
  have he : (roots (blocks n)).map ρ.o = List.replicate n x := by
    rw [List.map_congr_left ho]
    rw [List.map_const', roots_eq, List.length_map, List.length_range]
  have hs : Single x := ⟨by decide, _, _, rfl⟩
  have hd : (List.replicate n x).Pairwise (fun a b => b ≤ a) :=
    List.pairwise_replicate.mpr (.inr le_rfl)
  rw [← e, root_eq_roots (fun i hi => (ho i hi).symm ▸ hs) (by rwa [he]), he]
  apply eq_of_summands
  rw [(sumN_dec _ (fun t ht => (List.eq_of_mem_replicate ht).symm ▸ hs) hd).2,
    summands_mulT_eq (x := x) ⟨_, _, rfl⟩]

theorem exact_fs (n : Nat) : evaluate (expand peak n) = fs (evaluate peak) (natT n) := by
  rw [peak_eval, limit, fs_succ_arg]
  exact blocks_eval n

theorem peak_bounds : isOT (evaluate peak) = true ∧
    ∀ k : Nat, ∃ n, k+2 ≤ n ∧
      fs (evaluate peak) (natT k) ≤ evaluate (expand peak n) ∧
      evaluate (expand peak n) < evaluate peak := by
  have hv : isOT (evaluate peak) = true := by rw [peak_eval]; decide
  refine ⟨hv, fun k => ⟨k+2, le_rfl, ?_, ?_⟩⟩
  · rw [exact_fs, peak_eval, limit, fs_succ_arg, fs_succ_arg]
    exact mulT_le_of_le _ _ (by omega)
  · rw [exact_fs]
    exact (fs_ot_lt hv ⟨isOT_natT (k+2), by rw [peak_eval, limit, cof_succ_arg]; exact ⟨_, rfl⟩⟩).2

#print axioms exact_fs
#print axioms peak_bounds
end Ytosk.Inverse.Multiples

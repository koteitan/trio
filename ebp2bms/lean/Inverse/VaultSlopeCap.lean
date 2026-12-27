import Inverse.VaultSlopeSeries

/-! # A final 111 between two consecutive terms of the fundamental sequence -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

theorem original (d : Placed k L) (hc : Cons (cap k L) ρ) :
    Panel (cap k L) k 0 0 L ρ := by
  refine ⟨by rw [cap_size];omega,front_col _ (by unfold span;omega),?_,?_,?_,?_⟩
  · intro q hp hq
    rw [Nat.zero_add,front_col L hq];simp [bcol,hp.ne']
  · rw [Nat.zero_add,Nat.add_zero]
    exact of_cols (by rw [cap_size,Layers.size];omega) (fun i hi => tail_col k hi)
      (fun _ => (e0_of_col (cap_last k L)).le.trans (by decide : 1 ≤ 2)) d.1 hc
  · rw [Nat.zero_add];exact fun _ => e0_of_col (cap_last k L)
  intro t ht hl
  rw [cap_size] at hl;omega

theorem terminal_free (d : Placed k L) (hc : Cons (cap k L) ρ) :
    isUpg (cap k L) (Layers.size k L) ≠ true := by
  let M := cap k L
  have g := original d hc
  have hl : 0+Layers.size k L < M.length := by rw [cap_size];omega
  have hp := g.right_parent hl (by rw [Nat.zero_add,e1_of_col (cap_last k L)])
  rw [Nat.zero_add] at hp
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  have he : upg M t = some (Layers.size k L) := by simpa using hu
  obtain ⟨u,hm,hq,_,hh⟩ := upg_spec he
  rw [hp] at hq;cases hq
  have ht' := List.mem_range.mp ht
  have h : Layers.size k L = t+1 := by
    rcases hh with h|⟨_,h⟩
    · exact h
    rw [cap_size] at ht';omega
  have hn := (upg_e12 he).2
  have hs : span k ≤ t := by
    by_contra! hv
    apply hn
    have hh : col M t = (1,1,1) := by
      rw [front_col L hv]
      simp [bcol,show t ≠ 0 by unfold Layers.size span at h;omega,
      show (t-1)%3 = 0 by unfold Layers.size span at h;unfold span at hv;omega]
    exact e2_of_col hh
  have v := g.view
  rw [Nat.zero_add] at v
  have hl' : t < span k+(pieces L).length := by unfold Layers.size at h;omega
  rcases (v.past t hs hl').eq_or_lt with hh|hh
  · exact hn (e2_of_col (v.cols _ ((v.hits _).mpr ⟨hs,hl',hh.symm⟩)))
  exact v.unlinked _ hs hl' hh ⟨by omega,ht',.single ((par1_iff _ ht').mp hm)⟩

theorem value (d : Placed k L) (hs : standard (cap k L)) :
    evaluate (cap k L) = ceiling (high L k 1) := by
  let M := cap k L
  let r := Layers.size k L
  have hc := consistent hs.1 hs.2
  have g := original d hc
  have he : col M r = (1,1,1) := cap_last ..
  have hr : r+1 = M.length := (cap_size ..).symm
  have hl : 0+Layers.size k L < M.length := by rw [cap_size];omega
  have hp := g.right_parent hl (by rw [Nat.zero_add,e1_of_col he])
  rw [Nat.zero_add] at hp
  have ha : Atomic M := by
    refine ⟨List.length_pos_iff.mp g.root_lt,fun i hi hi' => ?_⟩
    rcases (show i ≤ r by omega).eq_or_lt with hv|hv
    · rw [hv,e0_of_col he];decide
    exact g.middle hi (by rw [Nat.zero_add];exact hv)
  have hv : (valuation M).v 0 = z := by rw [(hc _ g.root_lt).2,vRhs,e1_of_col g.root,if_pos rfl]
  have ht : (valuation M).o r = Lift.W := by
    have hr' : r < M.length := by omega
    rw [(hc _ hr').1,oRhs,(hc _ hr').2,vRhs,e1_of_col he,e2_of_col he,if_neg (by decide : (1:Nat) ≠ 0),
      if_neg (by decide : (1:Nat) ≠ 0),hp,vOpt,hv,children_last_nil hr]
    rfl
  have hu : cnt M (valuation M) 0 r = Lift.W := by
    rw [cnt,if_neg (by rw [he,bump,e1_of_col g.root];simp),if_neg (fun h => terminal_free d hc h.1),ht]
  have ho := (large d).valid
  have hh : (valuation M).o 0 = ceiling (high L k 1) := by
    rw [(hc _ g.root_lt).1,oRhs,hv,g.roots,if_pos hl,Nat.zero_add,List.map_append,
      List.map_singleton,sumN_snoc,g.contribution d hc hv,hu,add_eq_app (isOT_arg ho),
      sf_ot (isOT_arg ho)]
    exact sf_ot ho
  exact ((atom hc ha hs.1 hs.2 (by rw [hh];exact ho)).value hs.1 hs.2).trans hh

theorem at_step (d : Placed k L) (hs : standard (cap k L)) (n : Nat) :
    evaluate (expand (cap k L) (n+2)) = stage (high L k 1) n := by
  have h := outline d.1 (consistent hs.1 hs.2) (n+2)
  have ht := Std.exp (n+2) hs.1
  have hn := expand_ne_SRO hs.1 (n+2)
  have hc := consistent ht hn
  have hh := h.read d hc rfl (Nat.zero_le n)
  rw [start_zero] at hh
  have ha := atom hc (h.atomic d.1 hc (by omega)) ht hn (by rw [hh];exact (large d).shelf_ot _ _)
  exact (ha.value ht hn).trans hh

theorem sequence (b : T) (n : Nat) : fs (ceiling b) (natT n) = psi z (app b (Om (natT n))) z := by
  have hh : cof (app b Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  rw [ceiling,(omega_psi _ hh _).2,fs_app _ (by decide),Mountain.fs_W]

theorem between (d : Placed k L) (hs : standard (cap k L)) (n : Nat) :
    fs (evaluate (cap k L)) (natT (n+1)) < evaluate (expand (cap k L) (n+2)) ∧
    evaluate (expand (cap k L) (n+2)) < fs (evaluate (cap k L)) (natT (n+2)) := by
  rw [value d hs,at_step d hs,sequence,sequence]
  exact ⟨Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)),
    Graft.wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (Nat.lt_succ_self _))))⟩

theorem bounds (d : Placed k L) (hs : standard (cap k L)) : Remaining.At (cap k L) := by
  have ho : isOT (evaluate (cap k L)) = true := by rw [value d hs];exact (large d).valid
  have hh : cof (app (high L k 1) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ht : cof (evaluate (cap k L)) = .omega := by rw [value d hs];exact (omega_psi _ hh 0).1
  refine ⟨ho,fun n => ⟨n+2,le_rfl,?_⟩⟩
  obtain ⟨hu,hv⟩ := between d hs n
  exact ⟨((Nested.increasing ht (Nat.lt_succ_self _)).trans hu).le,
    hv.trans (Normal.omega_ot ho ht _).2⟩

#print axioms value
#print axioms between
#print axioms bounds
end Ytosk.Inverse.Incline


import Inverse.VaultStages

/-! # Closure under the two-level diagonal operation -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

open Groups (lift_shift)

namespace Pocket
variable {W : Room}
set_option maxHeartbeats 3500000


variable {S U : Nat → Mat} {F : T → T}
open Panel (Stable)
open Row (times panel_pre)


open Entry (under around join)
open Normal (small_app small_node)
variable {V : Nat → Mat}

namespace Double
variable (h : Stable S u) (g : Solid U v)


include h g
theorem pre (d : Nat) : Prefix (d+1) (attach S (more U) d) (top u v) :=
  (h.row.pre d).join (Entry.block_pre ((g.entry.pre _).join (Row.leaf _)))

theorem inner (hv : v < Lift.W) (c : Scope d)
    (supply : ∀ {R w}, Stable R w → amount w ≤ amount (top u v) →
      c.win (panel d (R d)) (node 0 (amount w))) :
    c.win (part S (more U) d) (node 0 (amount (top u v))) := by
  intro P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hp := panel_pre (pre h g d)
  have hr : Roots D.1 (c.val b (node 0 (amount (top u v)))) := (c.data s hp hs ho).2.2
  have hd : D.1 = c.leftM P ++ part S (more U) d := Spire.ctx _ _ _
  have hl := c.lim b (x:=node 0 (amount (top u v))) (by simp [node]) (limit u v 0).1
  apply close hp s hs
  refine Scheme.solved_seq (D:=D) (by rw [hd];simp [part,panel,attach,cell]) hr (hl 0).1 ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hl 0).1 (n+1)
  refine ⟨_,?_,hot,(Nested.increasing (hl 0).1 (Nat.lt_succ_self n)).le,hlt⟩
  rw [(hl _).2,(limit _ _ _).2] at hot ⊢
  have hh := (omega_ot (Spire.inner_ot c (b:=b) (x:=node 0 (amount (top u v))) hr.ot)
    (limit u v 0).1 (n+1)).2
  rw [(limit _ _ _).2] at hh
  have hw := ((psi_lt_psi_z_iff.mp hh).resolve_left (lt_irrefl _)).2
  rw [hd,expansion h g,step h g,← Spire.ctx]
  intro ht
  have hu := supply (stable h g hv (n+1)) hw.le s hb ht hot
  exact ⟨hu.seed.tree,hu.range⟩

omit h g in
theorem val_lim (b u v : T) (n : Nat) :
    cof (initial.val b (top u v)) = .omega ∧
    fs (initial.val b (top u v)) (natT n) = initial.val b (around u v (series u v n)) := by
  have hc : cof (app b (node 0 (amount (top u v)))) = .omega := by
    rw [cof_app _ (by simp [node])];exact (limit u v n).1
  refine ⟨(omega_psi z hc n).1,?_⟩
  change fs (psi z (app b (node 0 (amount (top u v)))) z) _ = _
  rw [(omega_psi _ hc _).2,fs_app _ (by simp [node]),(limit u v n).2];rfl

theorem outer (hv : v < Lift.W) : Supports (part S (more U) 1) (amount (top u v)) := by
  intro P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hp := pre h g 1
  have hr : Roots D.1 (initial.val b (top u v)) :=
    ((Scope.root initial).data s hp hs ho).2.2
  have hc := (val_lim b u v 0).1
  apply close (c:=Scope.root initial) hp s hs
  refine Scheme.solved_seq (D:=D) (by simp [D,part,panel,attach,cell]) hr hc ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot hc (n+1)
  refine ⟨_,?_,hot,(Nested.increasing hc (Nat.lt_succ_self n)).le,hlt⟩
  rw [(val_lim b u v _).2] at hot ⊢
  rw [show D.1 = P ++ part S (more U) 1 from rfl,expansion h g,step h g]
  intro ht
  have hh := (stable h g hv (n+1)).row.outer s hb ht hot
  exact ⟨hh.seed.tree,hh.range⟩

theorem row (hv : v < Lift.W) : Row (attach S (more U)) (top u v) := by
  refine ⟨pre h g,?_,?_,?_,outer h g hv⟩
  · intro d
    rw [attach,attach,← h.row.shift d,cell,cell,more,more,← g.entry.shift (d+1)]
    simp [lift_shift,TRIO.shiftr01]
  · rw [top,amount,← app_assoc]
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.row.high q hq
    rw [List.mem_singleton.mp hq];exact Entry.high_node _
  intro d a' hl c hc
  exact fun {_ _} s hb hs ho => inner h g hv c
    (fun {_ _} hr ht => hr.row.base a' (ht.trans hl) c hc) s hb hs ho

theorem advance (hv : v < Lift.W) : Stable (attach S (more U)) (top u v) := by
  intro W ha
  refine ⟨row h g hv,?_⟩
  intro d c hc
  apply inner h g hv c
  intro R w hr ht
  have hl : w ≤ top u v := by
    by_contra! hlt
    exact ht.not_gt ((app_lt_app_left_iff _).mpr hlt)
  have he : node 0 (amount w) ≤ node 0 (amount (top u v)) := by
    rcases ht.eq_or_lt with hh|hh
    · rw [hh]
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le
  exact fun {_ _} s hb hs ho => (hr W (Admits.lower ha hl)).holds d c (W.lower hc he) s hb hs ho

#print axioms advance
end Double
end Pocket
end Ytosk.Inverse.Vault

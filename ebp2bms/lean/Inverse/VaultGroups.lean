import Inverse.VaultPrefix

/-! # A common initial interval after each list of 211 groups -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Groups (pack label Placed)
namespace Peak
variable {W : List Mat} {L : List (Mat × T)}

theorem argument_large (h : Placed k L) (hn : L ≠ []) : one < Groups.arg L := by
  cases L using List.reverseRecOn with
  | nil => contradiction
  | append_singleton L p =>
    have ha : Placed k L := ⟨fun _ hp => h.1 _ (by simp [hp]),fun _ hp => h.2 _ (by simp [hp])⟩
    have hx : Groups.Small k p.2 := ⟨(h.1 p (by simp)).data.2.2.ot,h.2 p (by simp)⟩
    rw [Groups.arg,List.map_append,List.map_singleton,Groups.argument_snoc ha.arg_small.1.ot hx.ot]
    obtain ⟨s,y,he⟩ := hx.single.2
    rw [he]
    exact (one_le_of_ne_z ha.arg_small.2.ne').trans_lt (lt_add_principal s y _)

theorem pack_first (k : Nat) (W : List Mat) (hn : 0 < k ∨ W ≠ []) :
    (pack k W).take 3 = Mlen 3 := by
  cases k with
  | zero =>
    cases W with
    | nil => simp at hn
    | cons M W => rfl
  | succ k =>
    rw [Groups.pack,Groups.chain,Groups.stem,List.take_append_of_le_length
      (by rw [Mlen_length,Markers.width];omega),Mlen_take (by rw [Markers.width];omega)]

theorem pack_large (hs : standard (pack k W)) (h : Placed k (W.map label)) (hn : 0 < k ∨ W ≠ []) :
    Inlay.arg < Snoc.arg (pack k W) := by
  rw [Gaps.pack_arg hs h]
  apply psi_lt_psi.mpr
  left
  cases k with
  | zero =>
    have hm := argument_large h (by simp [hn.resolve_left (by decide)])
    exact omega_lt_omega (x:=one) (y:=Groups.arg (W.map label)) rfl h.arg_small.1.ot hm
  | succ k =>
    have hp := (h.arg_small.1.outer h.arg_small.2).pos
    exact psi_lt_psi.mpr (.inl ((z_lt_psi _ _ _).trans (Markers.tw_ge k hp)))

theorem closed_pack (gate : Gaps.Gate (pack k W)) (h : Placed k (W.map label))
    (hn : 0 < k ∨ W ≠ []) :
    After.Closed (pack k W) (pack k W ++ tailM)
      (Inlay.Sub.initial.arg (Snoc.arg (pack k W)) arg) := by
  have s := gate.base.seed
  have hp : standard (pack k W) := ⟨s.tree.data.1,s.tree.data.2.1⟩
  have hb := (pack_large hp h hn).le
  have hs := at_prefix s.atomic (pack_first k W hn) gate.ext
  exact edge.row.outer ⟨s,rfl⟩ hb hs (transfer edge.ot hb s.tree.data.2.2.ot (gate.big _))

theorem across_pack (hc : Limit.Core D) (ih : Earlier D) (h : Gaps.Gap D k W)
    (hn : 0 < k ∨ W ≠ []) (hl : ¬ TRIO.seqlex (pack k W ++ tailM) D.1) :
    Snoc.Ready D.1 := by
  have ht := closed_pack (Gaps.branch hc ih h).1 (Gaps.base_high hc ih h).2 hn
  exact ht.range D hc h.1.lower hl

#print axioms closed_pack
#print axioms across_pack
end Peak
end Ytosk.Inverse.Vault.Replay

import Inverse.VaultPeak

/-! # Reading the shifted copy in the diagonal from root data alone -/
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

open Groups (liftBy lift_shift lift_length)

theorem ground (ht : March.Data M x) (d : Nat) : Deep.Reading d (liftBy d M) x := by
  refine ⟨⟨?_,?_⟩,ht.roots.ot,?_⟩
  · intro i hi
    rw [lift_length] at hi
    rw [lift_entry _ hi];omega
  · intro hm
    have hl := List.length_pos_iff.mpr hm
    rw [lift_length] at hl
    have hi := ht.inv
    refine ⟨by rw [lift_entry _ hl,hi.e00,Nat.zero_add],?_⟩
    rw [lift_shift]
    simpa [entry,TRIO.shiftr01,List.getD_eq_getElem?_getD,hl] using hi.r12 0 (hi.r01 _ hi.e00)
  intro D N i p ρ h ha hs hc hf _
  have hd := ha.height
  have hi := ha.prev
  cases d with
  | zero => omega
  | succ d =>
    have hg := h.ground rfl rfl (by omega) ht.inv
    have he : (N.take i).length = i := by simp [ha.size]
    rw [lift_length]
    constructor
    · have hp : Deep.Place N D p (d+1) (N.take i).length := by rw [he];exact ha
      have hu := Deep.kids hg hp
      have hv := March.values hg ht hc
      rw [he] at hu hv
      unfold Woods.list
      rw [hu,← hv,List.map_map,List.map_map]
      apply List.map_congr_left
      intro j hj
      have hj' := hg.clean hj
      rw [he] at hj'; exact Lift.clean hj'
    intro j k hj hl hu
    have hh := (hg.source (by rw [he]; exact hj) (by rw [he]; exact hl) hu).1
    rw [he] at hh
    refine ⟨hh,?_⟩
    rcases (Classical.choose_spec (upg_spec hu)).2.2.2 with rfl|⟨_,hh⟩
    · by_contra! hl'
      have hv := hg.prev (by omega)
      rw [he,show i+M.length-1 = j by omega,hu] at hv
      contradiction
    omega


theorem from_reading (h : Badge.Reading 1 M x) (ha : Atomic P) (hp : standard P)
    (he : Snoc.arg P = b) (hm : M ≠ []) (hs : standard (P ++ M))
    (ho : isOT (psi z (app b x) z) = true) : March.Data (P ++ M) (psi z (app b x) z) := by
  have hat := h.shape.atomic ha
  have hv := read h ha hp he hm hs ho
  rw [Weak.atomic_root hat hs.1 hs.2] at hv
  rw [← hv]
  exact ⟨hs,Forest.atom (consistent hs.1 hs.2) hat hs.1 hs.2 (by rw [hv];exact ho)⟩

namespace Peak
def trunk : Mat := [(2,2,0),(3,1,0)]
def put (M : Mat) := panel 1 (trunk ++ liftBy 4 M)
def result (b x : T) := Inlay.Sub.initial.val b (node 1 (node 0 x))

theorem insert (ht : March.Data M x) (ha : Atomic P) (hp : standard P)
    (he : Snoc.arg P = b) (hs : standard (P ++ put M))
    (ho : isOT (result b x) = true) : March.Data (P ++ put M) (result b x) := by
  have hw : Spire.Prefix 3 ((3,1,0)::liftBy 4 M) (node 0 x) := by
    refine ⟨fun hi => Spire.node_floor (ground ht 4).shape.lower 0 hi,?_⟩
    intro N y hn hot
    exact Deep.plain_cons (ground ht 4) hn (r:=0) (c:=x) (sf_ot (isOT_app_left hot)) hot
  have hr := (Row.panel_pre (Entry.block_pre hw)).read (March.empty 1) (by
    rw [app_z_right];exact isOT_app_right (isOT_arg ho))
  rw [List.append_nil,app_z_right] at hr
  exact from_reading hr.simple ha hp he (by simp [put,panel,fixed,shell,Normal.block]) hs ho

#print axioms insert
end Peak
end Ytosk.Inverse.Vault.Replay

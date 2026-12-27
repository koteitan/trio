import Inverse.CrownLimit

/-! # Appending any certified countable forest after 321 -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}

open Groups (lift_shift)

structure Tail where
  left : Mat
  value : T
  pre : Prefix 3 left value
  base : Good (limitM ++ left) (Low.part (app Lift.W value))

def start : Tail := ⟨[],z,Prefix.empty 3,by rw [app_z_right,List.append_nil];exact limit_good⟩

namespace Tail
variable (p : Tail)

def branch (M : Mat) := limitM ++ (p.left ++ liftBy 3 M)
def item (x : T) := Low.part (app (app Lift.W p.value) x)

theorem floor : Badge.Floor 3 ((3,2,1)::p.left) := by
  rintro (_|i) hi
  · exact le_rfl
  exact p.pre.floor (Nat.lt_of_succ_lt_succ hi)

theorem read (ht : Deep.Reading 3 M x) (ho : isOT (p.item x) = true) :
    Deep.Reading 2 (limitM ++ (p.left ++ M)) (p.item x) := by
  have hv : isOT (app (app Lift.W p.value) x) = true := isOT_arg ho
  rw [app_assoc] at hv
  have hh := p.pre.read ht (isOT_app_right hv)
  rw [item,app_assoc] at ho ⊢
  have hr := Deep.tag_cons (Ramp.bare_fleet 4 0 1) (Mountain.bare_bundle 1).ot
    hh (March.empty 2) (c:=app Lift.W (app p.value x)) hv (sf_ot ho)
    (by rw [app_z_right];exact ho)
  rw [List.append_nil,app_z_right] at hr
  exact hr

theorem asPrefix (ht : Tree M x) : Prefix 2 (p.branch M) (p.item x) := by
  have hf : Badge.Floor 3 ((3,2,1)::p.left ++ liftBy 3 M) :=
    fun hi => Canopy.floor_app p.floor (Deep.ground ht 3).shape.lower hi
  refine ⟨fun hi => Spire.node_floor hf 0 hi,?_⟩
  intro N y hn ho
  rw [item,app_assoc] at ho ⊢
  have hv := isOT_app_left ho
  have hx : isOT (app Lift.W (app p.value x)) = true := isOT_arg hv
  exact Deep.tag_cons (Ramp.bare_fleet 4 0 1) (Mountain.bare_bundle 1).ot
    (p.pre.read (Deep.ground ht 3) (isOT_app_right hx)) hn
    (c:=app Lift.W (app p.value x)) hx (sf_ot hv) ho

theorem copies (B : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (B ++ p.branch M) n = B ++ many (p.branch (expand M 1)) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hw : Badge.Floor 3 (((3,2,1)::p.left) ++ liftBy 3 (expand M 1)) :=
    fun hi => Canopy.floor_app p.floor (Deep.ground (ht.child hm 1).1 3).shape.lower hi
  have hh := Badge.repeat_at (d:=2) (r:=0) B hw n
  conv_lhs => rw [he]
  simpa [branch,many,limitM,lift_shift,TRIO.shiftr01,List.append_assoc] using hh

theorem fill (ht : Tree D.1 x) : Good (p.branch D.1) (p.item x) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      rw [item,hx,app_z_right,hm,branch,lift_nil,List.append_nil]
      exact p.base
    intro f hf P b s hb hs ho
    let E : trio.State := ⟨_,hs⟩
    have hp := p.asPrefix ht
    have hr : Roots E.1 (f.val b (p.item x)) := ((Spire.Scope.root f).data s hp hs ho).2.2
    have he : E.1 = P ++ f.fixed ++ p.branch D.1 := (List.append_assoc _ _ _).symm
    apply close hp s hs
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · have ht' := (ht.child hm 1).1
      have hw := ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht'
      have hx : SuccPath (p.item x) := by
        rw [item,Groups.successor ht hm hz,← app_assoc]
        exact .base (fun h => (show one ≠ z by decide) (app_eq_z h).2) (isSucc_succ _)
      apply sequence (D:=E) hf s hb hr (by rw [he];simp [s.seed.atomic.1]) hx
      intro n
      refine ⟨n+2,_,by omega,by rw [he,p.copies _ ht hm hz],?_⟩
      rw [item,Low.part,Groups.successor ht hm hz,← app_assoc,fs_succ_arg]
      exact hw.copies (p.asPrefix ht') _
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl (n : Nat) : cof (p.item x) = .omega ∧
        fs (p.item x) (natT n) = p.item (fs x (natT n)) := by
      have hco : cof (app (app Lift.W p.value) x) = .omega := by rw [cof_app _ hx,hc]
      have hu := omega_psi one hco n
      rw [fs_app _ hx] at hu;exact hu
    have hv := f.val_lim b (x:=p.item x) (by simp [item,Low.part]) (hl 0).1
    have he' (M : Mat) : P ++ f.fixed ++ p.branch M =
        P ++ f.fixed ++ (limitM ++ p.left) ++ liftBy 3 M := by simp [branch]
    refine Scheme.moving_solved (D:=E) ⟨by decide,(hv 0).1,?_⟩ ht hm hz
      (he.trans (he' _)) hr known_ind
    intro n N hn
    let B : trio.State := ⟨N,hn.data.1,hn.data.2.1⟩
    have hlt : BMRank.rank B < BMRank.rank D :=
      (Woods.tree_lt hn ht).mpr (omega_ot ht.data.2.2.ot hc _).2
    have hw := ih B (BMRank.rank_lt_iff.mp hlt) hn
    have hot := (omega_ot hr.ot (hv 0).1 (n+1)).1
    rw [(hv _).2,(hl _).2] at hot ⊢
    rw [← he']
    exact hw.known hf s hb hot

#print axioms fill
end Tail
end Ytosk.Inverse.Crown


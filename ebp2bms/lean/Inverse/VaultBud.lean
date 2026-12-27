import Inverse.VaultAgain

/-! # Appending a certified countable forest inside the next repeated block -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

open Groups (lift_shift)

namespace Pocket
variable {W : Room}
set_option maxHeartbeats 3500000

structure Bud (W : Room) (u : T) where
  left : Nat → Mat
  shift : ∀ i, liftBy 1 (left i) = left (i+1)
  value : T
  pre : ∀ d, Prefix (d+1) (left d) value
  low : ∃ w, value = app u w ∧ LowHead w
  base : ∀ d, Holds W d (fixed d ++ left d) (node 0 (app Inlay.stop value))

namespace Bud
variable (p : Bud W u)

def branch (d : Nat) (M : Mat) := fixed d ++ ((p.left d) ++ liftBy (d+1) M)
def item (x : T) := node 0 (app (app Inlay.stop p.value) x)

theorem floor : Badge.Floor (d+1) (Canopy.piece (d+1) 1 Canopy.roof.1 ++ (p.left d)) :=
  fun hi => Canopy.floor_app (Canopy.piece_floor _ _ Canopy.roof_tree) (p.pre d).floor hi

theorem packet (ht : Deep.Reading (d+1) M x) (ho : isOT (p.item x) = true) :
    March.Read d 1 (Canopy.piece (d+1) 1 Canopy.roof.1 ++ ((p.left d) ++ M))
      (app (app Inlay.stop p.value) x) := by
  have hv : isOT (app (app Inlay.stop p.value) x) = true := isOT_arg ho
  rw [app_assoc] at hv ⊢
  rw [item,app_assoc] at ho
  exact read_shell Canopy.roof_tree (by decide) ((p.pre d).read ht (isOT_app_right hv)) ho

theorem read (ht : Deep.Reading (d+1) M x) (ho : isOT (p.item x) = true) :
    Deep.Reading d (fixed d ++ ((p.left d) ++ M)) (p.item x) := by
  have hh := (p.packet ht ho).cons (March.empty d) (r:=0) (sf_ot ho)
    (by rw [app_z_right];exact ho)
  rw [List.append_nil,app_z_right] at hh
  exact hh

theorem asPrefix (ht : Tree M x) : Prefix d (p.branch d M) (p.item x) := by
  have hf : Badge.Floor (d+1) (Canopy.piece (d+1) 1 Canopy.roof.1 ++ ((p.left d) ++ liftBy (d+1) M)) := by
    rw [← List.append_assoc]
    exact fun hi => Canopy.floor_app p.floor (Deep.ground ht (d+1)).shape.lower hi
  refine ⟨fun hi => Spire.node_floor hf 0 hi,?_⟩
  intro N y hn ho
  exact (p.packet (Deep.ground ht (d+1)) (isOT_app_left ho)).cons hn (r:=0)
    (sf_ot (isOT_app_left ho)) ho

theorem copies (B : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (B ++ p.branch d M) n = B ++ many (p.branch d (expand M 1)) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hw : Badge.Floor (d+1) ((Canopy.piece (d+1) 1 Canopy.roof.1 ++ (p.left d)) ++ liftBy (d+1) (expand M 1)) :=
    fun hi => Canopy.floor_app p.floor (Deep.ground (ht.child hm 1).1 (d+1)).shape.lower hi
  have hh := Badge.repeat_at (d:=d) (r:=0) B hw n
  conv_lhs => rw [he]
  simpa [branch,many,fixed,shell,block,lift_shift,TRIO.shiftr01,List.append_assoc] using hh

theorem shift_branch (M : Mat) (d : Nat) : liftBy 1 (p.branch d M) = p.branch (d+1) M := by
  have hf : liftBy 1 (fixed d) = fixed (d+1) := by simpa [panel] using zero.shift_panel d
  rw [branch,branch,← hf,← p.shift d]
  simp [lift_shift,TRIO.shiftr01,List.map_map,Function.comp_def,Nat.add_assoc]

theorem fill (ht : Tree D.1 x) : ∀ d, Holds W d (p.branch d D.1) (p.item x) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro d
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      rw [item,hx,app_z_right,hm,branch,lift_nil,List.append_nil]
      exact p.base d
    intro c hf P b s hb hs ho
    let E : trio.State := ⟨_,hs⟩
    have hp := p.asPrefix (d:=d) ht
    have hr : Roots E.1 (c.val b (p.item x)) := (c.data s hp hs ho).2.2
    have he : E.1 = c.leftM P ++ p.branch d D.1 := Spire.ctx c P _
    apply close hp s hs
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · have ht' := (ht.child hm 1).1
      have hw := ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht'
      have hx : SuccPath (p.item x) := by
        rw [item,Groups.successor ht hm hz,← app_assoc]
        exact .base (fun h => (show one ≠ z by decide) (app_eq_z h).2) (isSucc_succ _)
      apply sequence (D:=E) hf s hb hr (by rw [he];simp [branch,fixed,shell,block]) hx
      intro n
      refine ⟨n+2,_,by omega,by rw [he,p.copies _ ht hm hz],?_⟩
      rw [item,node,Groups.successor ht hm hz,← app_assoc,fs_succ_arg]
      exact W.copies (V:=fun i => p.branch i (expand D.1 1)) (fun i => p.asPrefix ht')
        (p.shift_branch _) hw _
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl (n : Nat) : cof (p.item x) = .omega ∧
        fs (p.item x) (natT n) = p.item (fs x (natT n)) := by
      have hco : cof (app (app Inlay.stop p.value) x) = .omega := by rw [cof_app _ hx,hc]
      have hu := omega_psi one hco n
      rw [fs_app _ hx] at hu;exact hu
    have hv := c.lim b (x:=p.item x) (by simp [item,node]) (hl 0).1
    have he' (M : Mat) : c.leftM P ++ p.branch d M =
        c.leftM P ++ (fixed d ++ (p.left d)) ++ liftBy (d+1) M := by simp [branch]
    refine Scheme.moving_solved (D:=E) ⟨by omega,(hv 0).1,?_⟩ ht hm hz
      (he.trans (he' _)) hr known_ind
    intro n N hn
    let B : trio.State := ⟨N,hn.data.1,hn.data.2.1⟩
    have hlt : BMRank.rank B < BMRank.rank D :=
      (Woods.tree_lt hn ht).mpr (omega_ot ht.data.2.2.ot hc _).2
    have hw := ih B (BMRank.rank_lt_iff.mp hlt) hn
    have hot := (omega_ot hr.ot (hv 0).1 (n+1)).1
    rw [(hv _).2,(hl _).2] at hot ⊢
    rw [← he']
    have hu : p.item (fs x (natT (n+1))) < p.item x :=
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr (omega_ot ht.data.2.2.ot hc _).2⟩)
    exact (hw d).known (W.lower hf hu.le) s hb hot

#print axioms fill


def scope (c : Scope d) : Scope (d+1) where
  f := c.f
  left := c.left ++ (fixed d ++ p.left d)
  F := fun y => c.F (p.item y)
  loc := by
    intro P ha N hi he
    rw [← List.append_assoc c.f.fixed,← List.append_assoc P] at he ⊢
    exact Badge.Located.child (A:=P++(c.f.fixed++c.left)) (d:=d) (r:=0)
      (c.loc ha) p.floor hi he
  read := by
    intro M y hm ho
    rw [List.append_assoc,List.append_assoc]
    exact c.read (p.read hm (c.inner ho)) ho
  inner := fun ho => isOT_app_right (isOT_arg (c.inner ho))
  pos := fun _ => c.pos (by simp [item,node])
  omega := by
    intro y hn hc n
    have hco : cof (app (app Inlay.stop p.value) y) = .omega := by rw [cof_app _ hn,hc]
    have hs := Normal.omega_psi one hco n
    rw [fs_app _ hn] at hs
    have hh := c.omega (by simp) hs.1 n
    rw [hs.2] at hh
    exact hh
  big := by
    intro y hn hc u
    have hne : app (app Inlay.stop p.value) y ≠ z := fun e => hn (app_eq_z e).2
    have hco : cof (app (app Inlay.stop p.value) y) = .big z := by rw [cof_app _ hn,hc]
    have hb : cof (Low.part (app (app Inlay.stop p.value) y)) = .big z := by
      rw [Low.part,cof,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco];rfl
    have hh := c.big (by simp [Low.part]) hb u
    have hf : fs (Low.part (app (app Inlay.stop p.value) y)) u = Low.part (app (app Inlay.stop p.value) (fs y u)) := by
      rw [Low.part,fs,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco]
      simp only [show lt z one = true from rfl,if_true]
      rw [fs_app _ hn];rfl
    rw [hf] at hh
    exact hh

end Bud
end Pocket
end Ytosk.Inverse.Vault

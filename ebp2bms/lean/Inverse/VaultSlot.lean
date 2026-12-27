import Inverse.VaultGeneral

/-! # Reaching the outer bound by a variable certified payload -/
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

def shell (d : Nat) (M : Mat) := block 0 d (Canopy.piece (d+1) 1 M)
def shellTerm (x : T) := Low.part (Canopy.fruit x)
def fixed (d : Nat) := shell d Canopy.roof.1

theorem read_shell (ht : Tree M x) (hm : M ≠ []) (hl : Deep.Reading (d+1) L y)
    (ho : isOT (Low.part (app (Canopy.fruit x) y)) = true) :
    March.Read d 1 (Canopy.piece (d+1) 1 M ++ L) (app (Canopy.fruit x) y) := by
  have hp : Canopy.Positive [(M,x)] := by
    intro p h;rw [List.mem_singleton.mp h];exact ⟨ht,hm⟩
  have hv : Canopy.total [(M,x)] = Canopy.fruit x := by
    rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right]
  have hh := Canopy.with_row hp (by simp) (by rw [hv];exact isOT_app_left (isOT_arg ho)) hl
    (U:=[]) (by simp [Groups.Sound]) rfl 1
  rw [hv,Canopy.entries_cons,show Canopy.entries (d+1) 1 [] = [] from rfl,
    show Mountain.row (d+1) 1 [] = [] from rfl,List.append_nil,List.append_nil,
    show Mountain.weight [] = z from rfl,show app z y = y from rfl] at hh
  exact ⟨_,hh,Mountain.total (isOT_arg ho)⟩

theorem shell_pre (d : Nat) (ht : Tree M x) (hm : M ≠ []) :
    Prefix d (shell d M) (shellTerm x) := by
  refine ⟨fun h => Spire.node_floor (Canopy.piece_floor (d+1) 1 ht) 0 h,?_⟩
  intro N y hn ho
  have hx : isOT (Low.part (app (Canopy.fruit x) z)) = true := by
    rw [app_z_right];exact isOT_app_left ho
  have hh := read_shell ht hm (March.empty (d+1)) hx
  rw [List.append_nil,app_z_right] at hh
  exact hh.cons hn (sf_ot (isOT_app_left ho)) ho

theorem shell_body (d : Nat) (ht : Tree M x) (hm : M ≠ []) (hl : x < Canopy.ceiling) :
    Body z (idx 0) (d+1) (Canopy.piece (d+1) 1 M) (Canopy.fruit x) := by
  have hg : Canopy.Good [(M,x)] := by
    refine ⟨?_,?_⟩
    · intro p hp;rw [List.mem_singleton.mp hp];exact ⟨ht,hm⟩
    rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right]
    exact Canopy.unit_ot ht hl
  have hh := Arbor.blocks_body z (d+1) 0 hg
  rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right,
    Canopy.entries_cons,show Canopy.entries (d+1) 1 [] = [] from rfl,List.append_nil] at hh
  exact hh

theorem slot_fs (n : Nat) :
    fs Inlay.slot (natT n) = shellTerm (fs Canopy.ceiling (natT n)) := by
  have hn : Canopy.ceiling ≠ z := by decide
  rw [Inlay.slot,node,(omega_psi _ (by decide : cof Inlay.stop = .omega) _).2,
    Inlay.stop,Canopy.fruit,Mountain.upper,
    (omega_psi _ (by decide : cof (app Lift.W Canopy.ceiling) = .omega) _).2,fs_app _ hn];rfl

theorem shell_form (P : Mat) (d : Nat) (M : Mat) : P ++ shell d M =
    (P ++ [(d,1,0),(d+1,2,1),(d+2,2,0)]) ++ liftBy (d+2) M := by
  rw [List.append_assoc];rfl

theorem fixed_good : Good a' (fixed d) Inlay.slot := by
  intro c hf P b s hb hs ho
  have hp := shell_pre d Canopy.roof_tree (by decide)
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (c.val b Inlay.slot) := (c.data s hp hs ho).2.2
  have hd : D.1 = c.leftM P ++ shell d Canopy.roof.1 := Spire.ctx c P _
  have hc := c.lim b Inlay.slot_ne (by decide)
  change Prefix d (fixed d) Inlay.slot at hp
  apply close hp s hs
  refine Scheme.moving_solved (D:=D) ⟨by omega,(hc 0).1,?_⟩ Canopy.roof_tree
    (by decide) (by decide) (hd.trans (shell_form _ _ _)) hr known_ind
  intro n N ht
  have hco : cof Canopy.ceiling = .omega := by decide
  have hn : N ≠ [] := by
    rintro rfl
    exact Normal.omega_pos hco n ht.eval.symm
  have hl := (omega_ot Canopy.ceiling_ot hco (n+1)).2
  have hot := (omega_ot hr.ot (hc 0).1 (n+1)).1
  rw [(hc _).2,slot_fs] at hot ⊢
  rw [← shell_form]
  exact (normalized (a':=a') (shell_body d ht hn hl) (Canopy.fruit_mono hl).le).known hf s hb hot

#print axioms fixed_good
end Ytosk.Inverse.Vault


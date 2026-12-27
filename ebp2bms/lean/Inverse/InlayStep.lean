import Inverse.ArborFinal

/-! # Under an index-one node, admit the endpoint as a lifted argument -/
namespace Ytosk.Inverse.Inlay
open T Levels Forest Graft
open Groups (liftBy)
open Normal (block omega_psi omega_ot feed)
open Stack (Tree Roots)
open Principal (standard)
open Canopy (fruit piece)
open Witness (highM)
variable {x b : T} {M N P : Mat} {D : trio.State}

def arg := fruit (Om one)
def stop := fruit Canopy.ceiling
def slot := node 0 stop
def inner (M : Mat) := piece 2 1 M
def outer (M : Mat) := block 0 1 (inner M)
def fixed := outer Canopy.roof.1

theorem slot_ot : isOT slot = true := by decide
theorem slot_ne : slot ≠ z := by decide
theorem stop_lt : stop < arg := by decide

theorem read (ht : Tree M x) (hm : M ≠ []) (ho : isOT (node 0 (fruit x)) = true) :
    Badge.Reading 1 (outer M) (node 0 (fruit x)) := by
  have hp : Canopy.Positive [(M,x)] := by
    intro p h;rw [List.mem_singleton.mp h];exact ⟨ht,hm⟩
  have hv : Canopy.total [(M,x)] = fruit x := by
    rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right]
  have hh := Canopy.with_row hp (by simp) (hv.symm ▸ isOT_arg ho) (March.empty 2)
    (U:=[]) (by simp [Groups.Sound]) rfl 1
  rw [hv,Canopy.entries_cons,show Canopy.entries 2 1 [] = [] from rfl,
    show Mountain.row 2 1 [] = [] from rfl,List.append_nil,List.append_nil,List.append_nil,
    show Mountain.weight [] = z from rfl,app_z_right,app_z_right] at hh
  have hr : March.Read 1 1 (inner M) (fruit x) := ⟨_,hh,Mountain.total (isOT_arg ho)⟩
  have he := hr.cons (March.empty 1) (sf_ot ho) (by rw [app_z_right];exact ho)
  rw [List.append_nil,app_z_right] at he
  exact he.simple

theorem rep (s : After.Base P b) (hb : arg ≤ b)
    (ht : Tree M x) (hm : M ≠ []) (hl : x < Canopy.ceiling)
    (ho : isOT (wrap b (node 0 (fruit x))) = true) :
    Arbor.Rep P b (P ++ outer M) (wrap b (node 0 (fruit x))) := by
  have hg : Canopy.Good [(M,x)] := by
    refine ⟨?_,?_⟩
    · intro p h;rw [List.mem_singleton.mp h];exact ⟨ht,hm⟩
    rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right]
    exact Canopy.unit_ot ht hl
  have hc : Arbor.Body b (idx 0) 2 (inner M) (fruit x) := by
    have hh := Arbor.blocks_body b 2 0 hg
    rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right,
      Canopy.entries_cons,show Canopy.entries 2 1 [] = [] from rfl,List.append_nil] at hh
    exact hh
  have ha := isOT_arg ho
  have hh := isOT_app_right ha
  have hu : fruit x < b := (Canopy.fruit_mono hl).trans_le (stop_lt.le.trans hb)
  have hne : b ≠ z := ((z_le _).trans_lt hu).ne'
  have he : feed z b 0 (fruit x) = app b (node 0 (fruit x)) :=
    step_append hh ha (fun h => (hu.not_gt h).elim)
  have hf : Ramp.Edge z b b 0 (fruit x) :=
    .inl ⟨fun e => (hne e).elim,.inl ⟨hh,by rw [he];exact ho,ha,ha,fun _ e => (hu.not_gt e).elim,
      fun e => (hne e).elim⟩⟩
  have hr := (Arbor.Run.root (g:=b) (d:=1) s.seed.tree.data.2.2.ot).join hc hf
  rw [he] at hr
  exact ⟨_,_,hr.body,rfl,rfl⟩

theorem seq (b : T) (n : Nat) : fs (wrap b slot) (natT n) =
    wrap b (node 0 (fruit (fs Canopy.ceiling (natT n)))) := by
  have hc : cof Canopy.ceiling = .omega := by decide
  have hn : Canopy.ceiling ≠ z := by decide
  have hs : cof stop = .omega := by decide
  have ha : cof (app b slot) = .omega := by rw [cof_app _ slot_ne];decide
  rw [wrap,(omega_psi _ ha _).2,fs_app _ slot_ne,slot,node,(omega_psi _ hs _).2,
    stop,fruit,Mountain.upper,(omega_psi _ (show cof (app Lift.W Canopy.ceiling) = .omega by decide) _).2,
    fs_app _ hn];rfl

theorem form (P M : Mat) : P ++ outer M =
    (P ++ [(1,1,0),(2,2,1),(3,2,0)]) ++ liftBy 3 M := by
  rw [List.append_assoc];rfl

theorem solved (s : After.Base P b) (hb : arg ≤ b) (he : D.1 = P ++ fixed)
    (ho : isOT (wrap b slot) = true) :
    Scheme.Solved P (Arbor.Rep P b) D (wrap b slot) := by
  have hs : standard (P ++ fixed) := he ▸ D.2
  have hr := ((read Canopy.roof_tree (by decide) slot_ot).roots s.seed s.eq (by decide) hs ho).2
  rw [← show outer Canopy.roof.1 = fixed from rfl] at he
  have hd := he.trans (form _ _)
  refine Scheme.moving_solved ⟨by decide,?_,?_⟩ Canopy.roof_tree (by decide) (by decide)
    hd (by rw [he];exact hr) (fun E _ _ ht hot => (Arbor.resolve (D:=E) s ht hot).1)
  · apply (omega_psi _ _ 0).1
    rw [cof_app _ slot_ne];decide
  intro n N ht
  have hc : cof Canopy.ceiling = .omega := by decide
  have hn : N ≠ [] := by
    rintro rfl
    exact Normal.omega_pos hc n ht.eval.symm
  have hl := (omega_ot Canopy.ceiling_ot hc (n+1)).2
  have hot := (omega_ot ho (show cof (wrap b slot) = .omega by
    apply (omega_psi _ _ 0).1
    rw [cof_app _ slot_ne];decide) (n+1)).1
  rw [seq] at hot ⊢
  rw [← form]
  exact rep s hb ht hn hl hot

#print axioms solved
end Ytosk.Inverse.Inlay

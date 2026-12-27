import Inverse.Climb

/-! # Values of the increasingly high triples after the initial (210) -/
namespace Ytosk.Inverse.Climb
open T Levels Forest
open Graft hiding endArg
open Groups (liftBy)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k D q : Nat} {x y a b c : T} {ρ : Valn}
open Mountain (upper)
open Nested

open Normal (omega_psi omega_ot block)
open Principal (standard)
open Pier (endArg)

def ceiling := psi z (upper Lift.W) z
def summit : trio.State := ⟨Beacon.summit.1 ++ [(1,1,1)],by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 4 (by decide)
  have h2 := std_take (Std.exp 2 h1) 4 (by decide)
  have h3 := std_take (Std.exp 2 h2) 4 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  exact ⟨std_take (Std.exp 2 h6) 4 (by decide),by decide⟩⟩

theorem ot : isOT ceiling = true := by decide
theorem limit : cof ceiling = .omega := rfl
theorem seq (n : Nat) : fs ceiling (natT n) = psi z (upper (Om (natT n))) z := by
  rw [ceiling,(omega_psi _ (show cof (upper Lift.W) = .omega from rfl) _).2,upper,
    (omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl

theorem root_ot (r : Nat) : isOT (psi z (spike r) z) = true := by
  have h := (omega_ot ot limit (r+2)).1
  rw [seq] at h;exact h

theorem spike_ot (r : Nat) : isOT (spike r) = true := isOT_arg (root_ot _)
theorem node_ot (j r : Nat) : isOT (node j (spike r)) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,spike_ot _,rfl,z_le _,fun _ hq =>
    comps_lt (root_ot _) _ (comps_mono (z_le _) hq)⟩

theorem mono : StrictMono spike := fun _ _ hh =>
  Nested.upper_mono (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega))))

theorem append_ot (j r s : Nat) : isOT (app (spike j) (node r (spike s))) = true := by
  apply isOT_app_of (spike_ot _) (node_ot _ _)
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (Normal.small_node _ _).le.trans (Mountain.upper_ge _)

theorem merge (j r s : Nat) (hh : j < s) :
    sf (node r (app (spike j) (node (r+1) (spike s)))) = node r (spike s) := by
  have he : spArg (idx r) z (spike j) = spike j := by
    have h := sf_psi_spArg (isOT_natT (r+1)) (spike_ot j)
    exact (psi.inj (h.symm.trans (sf_ot (node_ot r j)))).2.1
  rw [node,sf_psi_spArg (show isOT (idx r) = true from isOT_natT _) (append_ot _ _ _),spArg_app,he]
  have hl : idx r < idx (r+1) := Strip.mono (by omega)
  change psi (idx r) (step (idx r) (spike j) (idx (r+1)) (spike s) z) z = _
  rw [step,if_pos ⟨mono hh,psi_lt_psi_z_iff.mpr (.inl hl)⟩,H_eq (node_ot _ _)]
  have hu : lt (spike s) (psi (succ (idx (r+1))) z z) ≠ true := by
    rw [show succ (idx (r+1)) = idx (r+2) from (Normal.idx_succ _).symm]
    exact ((Normal.small_node (r+2) z).trans_le (Mountain.upper_ge _)).asymm
  unfold spike upper at hu ⊢
  rw [split,if_neg hu,split,if_pos rfl,app_z_right];rfl

def ramp (d r : Nat) : Nat → Mat
  | 0 => []
  | n+1 => block r d (pair d r ++ ramp (d+1) (r+1) n)

theorem read (d r n : Nat) : Reading d (ramp d r (n+1)) (node r (spike (r+n))) := by
  induction n generalizing d r with
  | zero =>
    have h := pair_cons (r := r) (c := spike r) (spike_ot r) (Alternating.empty (d+1))
      (Alternating.empty d) (by simpa using spike_ot r)
      (by rw [app_z_right];exact sf_ot (node_ot r r)) (by simpa using node_ot r r)
    simpa [ramp] using h
  | succ n ih =>
    have h := pair_cons (r := r) (c := spike (r+1+n)) (spike_ot r) (ih (d+1) (r+1))
      (Alternating.empty d) (append_ot _ _ _) (merge _ _ _ (by omega)) (by simpa using node_ot r (r+1+n))
    rw [ramp,show r+n.succ = r+1+n by omega];simpa using h


theorem copy (i : Nat) : TRIO.gcopy summit.1 0 3 1 1 i =
    [(i,i,0),(i+1,i+1,1),(i+2,i+1,0)] := by
  have h1 : TRIO.le1 summit.1 0 1 := ⟨by decide,by decide,.single ((par1_iff _ (by decide : 1 < summit.1.length)).mp (by decide))⟩
  have h2 : TRIO.le1 summit.1 0 2 := ⟨by decide,by decide,.single ((par1_iff _ (by decide : 2 < summit.1.length)).mp (by decide))⟩
  have h0 : TRIO.le1 summit.1 0 0 := TRIO.le1_refl (by decide)
  simp only [TRIO.gcopy,show List.range' 0 3 = [0,1,2] by decide,List.map_cons,List.map_nil,
    if_pos h0,if_pos h1,if_pos h2,← entry_eq]
  change [(0+i*1,0+i*1,0),(1+i*1,1+i*1,1),(2+i*1,1+i*1,0)] = _
  simp [Nat.add_comm]

theorem expand_eq (n : Nat) : expand summit.1 (n+1) = Beacon.summit.1 ++ ramp 1 0 n := by
  have he : TRIO.srow summit.1 (summit.1.length-1) = 2 := by decide
  have hp : par summit.1 (TRIO.srow summit.1 (summit.1.length-1)) (summit.1.length-1) = some 0 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp,he]
  change TRIO.gexp summit.1 0 3 1 1 (n+1) = _
  have hh (j n : Nat) : ((List.range n).map (j+1+·)).flatMap (TRIO.gcopy summit.1 0 3 1 1) =
      ramp (j+1) j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [ramp,Nat.add_comm n 1,List.range_add,List.map_append,List.flatMap_append]
      have hx : ((List.range n).map (1+·)).map (j+1+·) = (List.range n).map (j+1+1+·) := by
        simp only [List.map_map,Function.comp_def,Nat.add_assoc]
      rw [hx,ih,show List.range 1 = [0] by decide,List.map_singleton,List.flatMap_cons,copy]
      simp [block,pair,tip]
  rw [TRIO.gexp,TRIO.gcopies,Nat.add_comm n 1,List.range_add,List.flatMap_append]
  rw [show List.range 1 = [0] by decide,List.flatMap_cons,copy,List.flatMap_nil,List.append_nil,List.take_zero,List.nil_append]
  exact congrArg (Beacon.summit.1 ++ ·) (hh 0 n)


theorem ramp_data (n : Nat) :
    Atomic (expand summit.1 (n+2)) ∧ isOT (Snoc.arg (expand summit.1 (n+2))) = true ∧
      Roots (expand summit.1 (n+2)) (psi z (spike n) z) := by
  have hs : standard (expand summit.1 (n+2)) := (trio.step summit (n+2)).2
  rw [expand_eq] at hs ⊢
  have hh : Badge.Reading 1 (ramp 1 0 (n+1)) (node 0 (spike n)) := by
    simpa only [Nat.zero_add] using (read 1 0 n).simple
  have ha := hh.shape.atomic Alternating.start.seed.atomic
  have hn : isOT (app endArg (node 0 (spike n))) = true := by
    apply isOT_app_of (by decide) (node_ot _ _)
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact (Normal.small_node _ _).le.trans (Mountain.upper_ge _)
  have hv := hh.raw Alternating.start.seed Alternating.start.eq (by rw [ramp];simp [block]) hs hn
  have ho := hv.symm ▸ hn
  refine ⟨ha,ho,?_⟩
  have hl : endArg < spike n := (show endArg < spike 0 by decide).trans_le (mono.monotone (Nat.zero_le n))
  have hx := Snoc.root_formula ha hs.1 hs.2 ho
  have he := Alternating.normalize (node_ot 0 n) hn
  change psi z (spArg z endArg (node 0 (spike n))) z = Alternating.result endArg (spike n) at he
  rw [Alternating.result,if_pos hl] at he
  rw [hv,spArg_app,← Alternating.start.eq,Alternating.start.seed.normal,he] at hx
  rw [← hx]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hx];exact root_ot _)

theorem child (n : Nat) : evaluate (expand summit.1 (n+2)) = fs ceiling (natT (n+2)) := by
  rw [seq]
  exact (ramp_data n).2.2.value (trio.step summit (n+2)).2.1 (trio.step summit (n+2)).2.2

theorem summit_eval : evaluate summit.1 = ceiling := by decide

theorem bounds : Remaining.At summit.1 := by
  rw [Remaining.At,summit_eval]
  refine ⟨ot,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [child]
  exact ⟨(increasing limit (by omega : n < n+2)).le,(omega_ot ot limit _).2⟩

theorem ready (ih : Earlier summit) : Snoc.Ready summit.1 :=
  ⟨certify ih ⟨by decide,by
    intro i hi hl
    change i < 4 at hl
    interval_cases i <;> decide⟩ (by decide) bounds,by decide⟩

#print axioms child
#print axioms bounds
#print axioms ready
end Ytosk.Inverse.Climb

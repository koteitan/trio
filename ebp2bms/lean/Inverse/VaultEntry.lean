import Inverse.VaultContext

/-! # Adjoining a countable forest after a variable prefix inside 220 -/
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

variable {S : Nat → Mat}
variable {U : Nat → Mat}

def cell (U : Nat → Mat) (d : Nat) : Mat := (d,2,0)::U d
def attach (S U : Nat → Mat) (d : Nat) := S d ++ cell U (d+1)

structure Entry (U : Nat → Mat) (v : T) : Prop where
  pre : ∀ d, Prefix (d+1) (U d) v
  shift : ∀ d, liftBy 1 (U d) = U (d+1)
  insert : ∀ {S u}, Row S u → Row (attach S U) (app u (node 1 v))

namespace Entry
open Groups (lift_shift)
open BMRank (rank)

theorem empty : Entry (fun _ => []) z :=
  ⟨fun _ => Prefix.empty _,fun _ => lift_nil _,fun h => h.next⟩

def fill (U : Nat → Mat) (M : Mat) (d : Nat) := U d ++ liftBy (d+1) M

theorem block_pre (hp : Prefix (d+1) M x) : Prefix d ((d,2,0)::M) (node 1 x) := by
  refine ⟨fun hi => Spire.node_floor hp.floor 1 hi,?_⟩
  intro N y hn ho
  have hh := hp.read (March.empty _) (by rw [app_z_right];exact isOT_arg (isOT_app_left ho))
  rw [List.append_nil,app_z_right] at hh
  exact Deep.plain_cons hh hn (r:=1) (c:=x) (sf_ot (isOT_app_left ho)) ho

theorem make (h : Row S u) (hp : ∀ d, Prefix d (cell U d) (node 1 x))
    (hs : ∀ d, liftBy 1 (U d) = U (d+1))
    (hl : Row.Local (attach S U) (app u (node 1 x))) :
    Row (attach S U) (app u (node 1 x)) := by
  refine Row.build (fun d => (h.pre d).join (hp _)) ?_ ?_ hl
  · intro d
    rw [attach,attach,← h.shift d]
    simp only [cell,lift_shift,TRIO.shiftr01,List.map_append,List.map_cons]
    have he := hs d.succ
    rw [lift_shift,TRIO.shiftr01] at he
    rw [he]
  rw [amount,← app_assoc]
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact h.high q hq
  rw [List.mem_singleton.mp hq]
  cases x with
  | z => exact le_rfl
  | psi => exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)).le


theorem form (A : Mat) (S U : Nat → Mat) (d : Nat) (M : Mat) :
    A ++ panel d (attach S (fill U M) d) =
    A ++ panel d (S d) ++ cell U (d+1) ++ liftBy (d+2) M := by
  simp [panel,attach,cell,fill]

variable (g : Entry U v)
include g

theorem fill_shift (M : Mat) (d : Nat) : liftBy 1 (fill U M d) = fill U M (d+1) := by
  rw [fill,fill,← g.shift d]
  simp [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]

theorem fill_pre (ht : Tree M x) (d : Nat) :
    Prefix d (cell (fill U M) d) (node 1 (app v x)) := by
  have hh := g.pre d
  refine ⟨fun hi => Spire.node_floor (Canopy.floor_app hh.floor (Deep.ground ht (d+1)).shape.lower) 1 hi,?_⟩
  intro N y hn ho
  have hx := isOT_app_left ho
  exact Deep.plain_cons (hh.read (Deep.ground ht (d+1)) (isOT_arg hx)) hn (r:=1) (c:=app v x)
    (sf_ot hx) ho

theorem repeat_cell (B : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (B ++ cell (fill U M) d) n = B ++ many (cell (fill U (expand M 1)) d) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hw : Badge.Floor (d+1) (fill U (expand M 1) d) := by
    intro i hi
    exact Canopy.floor_app (g.pre d).floor (Deep.ground (ht.child hm 1).1 (d+1)).shape.lower hi
  rw [many,cell,cell,← Badge.repeat_at (d:=d) (r:=1) B hw n]
  conv_lhs => rw [he]
  simp [fill,lift_shift,TRIO.shiftr01,List.append_assoc]

open Row (times)
theorem add_tree (ht : Tree D.1 x) : ∀ {S u}, Row S u →
    Row (attach S (fill U D.1)) (app u (node 1 (app v x))) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro S u h
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      have he : fill U [] = U := by funext d;simp [fill,lift_nil]
      rw [hm,he,hx,app_z_right];exact g.insert h
    apply make h (g.fill_pre ht) (g.fill_shift _)
    intro d P A F E ctx hd hr
    have hn : E.1 ≠ [] := by rw [hd];simp [panel,attach,cell]
    have hx : node 1 (app v x) ≠ z := by simp [node]
    have hu : app u (node 1 (app v x)) ≠ z := fun he => hx (app_eq_z he).2
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · let N := expand D.1 1
      let y := evaluate N
      have ht' : Tree N y := (ht.child hm 1).1
      have hy : app v x = app (app v y) one := by rw [show x = app y one from Groups.successor ht hm hz,app_assoc]
      have hc : cof (app u (node 1 (app v x))) = .omega := by
        rw [cof_app _ hx,hy];exact cof_succ_arg _ _
      have hf := ctx.lim hu hc
      refine Scheme.solved_seq (D:=E) hn hr (hf 0).1 ?_ known_ind
      intro n
      have hs : fs (app u (node 1 (app v x))) (natT (n+2)) = app u (mulT (node 1 (app v y)) (n+2)) := by
        rw [fs_app _ hx,hy,node,fs_succ_arg];rfl
      have he : expand E.1 (n+2) = A ++ panel d (times S (fun i => cell (fill U N) (i+1)) (n+2) d) := by
        rw [hd,panel,attach,← List.append_assoc,← List.append_assoc,g.repeat_cell _ ht hm hz]
        simp [N,panel,times]
      have hh := h.iterateRows (M:=fun i => cell (fill U N) (i+1)) (x:=node 1 (app v y))
        (fun g => ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht' g) (n+2)
      have hv : app u (mulT (node 1 (app v y)) (n+2)) ≤ app u (node 1 (app v x)) := by
        rw [hy]
        apply le_of_lt
        apply (app_lt_app_left_iff _).mpr
        exact mulT_lt (x:=node 1 (app v y)) (w:=node 1 (app (app v y) one))
          (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by decide : one ≠ z)⟩))
          ⟨_,_,rfl⟩ (by simp [node]) _
      obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hf 0).1 (n+2)
      refine ⟨_,?_,hot,(Nested.increasing (hf 0).1 (by omega : n < n+2)).le,hlt⟩
      rw [(hf _).2,hs] at hot ⊢
      rw [he]
      exact ctx.use hh hv hot
    obtain ⟨_,hc⟩ := Tower.limit_cof ht hm hz
    have hx' : x ≠ z := fun he => by rw [he] at hc;contradiction
    have hs := omega_psi (idx 1) (show cof (app v x) = .omega by rw [cof_app _ hx',hc])
    have hlim : cof (app u (node 1 (app v x))) = .omega := by
      rw [cof_app _ hx];exact (hs 0).1
    have hf := ctx.lim hu hlim
    refine Scheme.moving_solved (D:=E) ⟨by omega,(hf 0).1,?_⟩ ht hm hz
      (hd.trans (form _ _ _ _ _)) hr known_ind
    intro n N hN
    let B : trio.State := ⟨N,hN.data.1,hN.data.2.1⟩
    have hlt := (omega_ot ht.data.2.2.ot hc (n+1)).2
    have hB : rank B < rank D := (Woods.tree_lt hN ht).mpr hlt
    have hh := ih B (BMRank.rank_lt_iff.mp hB) hN h
    have hot := (omega_ot hr.ot (hf 0).1 (n+1)).1
    rw [(hf _).2,fs_app _ hx,node,(hs _).2,fs_app _ hx'] at hot ⊢
    rw [← form]
    exact ctx.use hh ((app_lt_app_left_iff _).mpr
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr hlt⟩))).le hot

#print axioms add_tree
end Entry
end Ytosk.Inverse.Vault

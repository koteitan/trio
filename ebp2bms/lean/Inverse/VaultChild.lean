import Inverse.VaultEntryDiag

/-! # Inserting a certified countable forest into a child of 220 -/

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

namespace Entry
open Groups (lift_shift)
variable (g : Entry U v)

open BMRank (rank)
open Row (times)

def sprig (M : Mat) (d : Nat) : Mat := (d+1,1,0)::liftBy (d+2) M
def add (U : Nat → Mat) (M : Mat) (d : Nat) := U d ++ sprig M d

theorem repeat_add {V : Nat → Mat} (step : ∀ {U v}, Entry U v →
    Entry (fun d => U d ++ V d) (app v x)) (g : Entry U v) (n : Nat) :
    Entry (times U V n) (app v (mulT x n)) := by
  induction n generalizing U v with
  | zero =>
    have he : times U V 0 = U := by funext d;simp [times,many]
    rw [he,mulT,app_z_right];exact g
  | succ n ih =>
    have he : times U V (n+1) = times (fun d => U d ++ V d) V n := by
      funext d
      rw [times,many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp [times,many]
    rw [he,mulT,← app_assoc];exact ih (step g)

theorem form_add (A : Mat) (S U : Nat → Mat) (d : Nat) (M : Mat) :
    A ++ panel d (attach S (add U M) d) =
    A ++ panel d (attach S U d) ++ [(d+2,1,0)] ++ liftBy (d+3) M := by
  simp [panel,attach,cell,add,sprig]

def around (u v y : T) := app u (node 1 (app v y))

theorem around_lt (u v : T) (h : x < y) : around u v x < around u v y :=
  (app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr h⟩))

theorem around_lim (u v : T) (hx : x ≠ z) (hc : cof x = .omega) (i : Nat) :
    cof (around u v x) = .omega ∧ fs (around u v x) (natT i) = around u v (fs x (natT i)) := by
  have hn : node 1 (app v x) ≠ z := by simp [node]
  have hh := omega_psi (idx 1) (show cof (app v x) = .omega by rw [cof_app _ hx,hc]) i
  rw [around,cof_app _ hn,fs_app _ hn,node,hh.2,fs_app _ hx]
  exact ⟨hh.1,rfl⟩

theorem grow (ht : Tree D.1 x) : ∀ {U v}, Entry U v →
    Entry (add U D.1) (app v (node 0 x)) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro U v g
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      have he : add U [] = next U := by funext d;simp [add,sprig,next,lift_nil]
      rw [hm,he,hx];exact g.extend
    have hp (d : Nat) : Prefix (d+1) (add U D.1 d) (app v (node 0 x)) := by
      refine (g.pre d).join ⟨fun hi => Spire.node_floor (Deep.ground ht (d+2)).shape.lower 0 hi,?_⟩
      intro N y hn ho
      exact Deep.plain_cons (Deep.ground ht (d+2)) hn (r:=0) (c:=x) (sf_ot (isOT_app_left ho)) ho
    have hs (d : Nat) : liftBy 1 (add U D.1 d) = add U D.1 (d+1) := by
      rw [add,add,← g.shift d]
      simp [sprig,lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]
    refine ⟨hp,hs,?_⟩
    intro S u h
    apply make h (fun d => block_pre (hp d)) hs
    intro d P A F E ctx hd hr
    change Roots E.1 (F (around u v (node 0 x))) at hr
    have hn : E.1 ≠ [] := by rw [hd];simp [panel,attach,cell]
    have hx : node 0 x ≠ z := by simp [node]
    have hu : around u v (node 0 x) ≠ z := fun he => by simpa [node] using (app_eq_z he).2
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · let N := expand D.1 1
      let y := evaluate N
      have ht' : Tree N y := (ht.child hm 1).1
      have hy : x = app y one := Groups.successor ht hm hz
      have hc : cof (node 0 x) = .omega := by rw [hy];exact cof_succ_arg _ _
      have hl := around_lim u v hx hc
      have hf := ctx.lim hu (hl 0).1
      refine Scheme.solved_seq (D:=E) hn hr (hf 0).1 ?_ known_ind
      intro n
      have he : expand E.1 (n+2) = A ++ panel d (attach S (times U (sprig N) (n+2)) d) := by
        rw [hd,form_add]
        simpa [N,times,sprig,many,panel,attach,cell,List.append_assoc] using
          Levels.duplicate (d:=d+2) (r:=0) (A ++ panel d (attach S U d)) .nil ht hm hz (n+2)
      have hh := repeat_add (V:=sprig N) (x:=node 0 y)
        (fun g => ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht' g) g (n+2)
      have hv : mulT (node 0 y) (n+2) < node 0 x := by
        rw [hy]
        exact mulT_lt (x:=node 0 y) (w:=node 0 (app y one))
          (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by decide : one ≠ z)⟩))
          ⟨_,_,rfl⟩ (by simp [node]) _
      obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hf 0).1 (n+2)
      refine ⟨_,?_,hot,(Nested.increasing (hf 0).1 (by omega : n < n+2)).le,hlt⟩
      have hfs : fs (node 0 x) (natT (n+2)) = mulT (node 0 y) (n+2) := by
        rw [hy];exact fs_succ_arg _ _ _
      rw [(hf _).2,(hl _).2,hfs] at hot ⊢
      rw [he]
      exact ctx.use (hh.insert h) (around_lt u v hv).le hot
    obtain ⟨_,hc⟩ := Tower.limit_cof ht hm hz
    have hq := omega_psi (idx 0) hc
    have hl := around_lim u v hx (hq 0).1
    have hf := ctx.lim hu (hl 0).1
    refine Scheme.moving_solved (D:=E) (y:=F (around u v (node 0 x))) ⟨by omega,(hf 0).1,?_⟩ ht hm hz
      (hd.trans (form_add _ _ _ _ _)) hr known_ind
    intro n N hN
    let B : trio.State := ⟨N,hN.data.1,hN.data.2.1⟩
    have hlt := (omega_ot ht.data.2.2.ot hc (n+1)).2
    have hB : rank B < rank D := (Woods.tree_lt hN ht).mpr hlt
    have hh := ih B (BMRank.rank_lt_iff.mp hB) hN g
    have hot := (omega_ot hr.ot (hf 0).1 (n+1)).1
    rw [(hf _).2,(hl _).2,node,(hq _).2] at hot ⊢
    rw [← form_add]
    exact ctx.use (hh.insert h) (around_lt u v (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hlt⟩))).le hot

#print axioms grow
end Entry
end Ytosk.Inverse.Vault

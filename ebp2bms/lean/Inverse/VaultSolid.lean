import Inverse.VaultPanel

/-! # A closure property preserved when adding countable subtrees -/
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

def Admits (W : Room) (u : T) := ∀ {y}, Shallow (amount u) y → W.allows y

theorem Admits.lower (h : Admits W u) (hl : v ≤ u) : Admits W v := by
  have hl' : amount v ≤ amount u := by
    rcases hl.eq_or_lt with rfl|hl
    · exact le_rfl
    exact ((app_lt_app_left_iff _).mpr hl).le
  intro y hy
  apply h
  rcases hy with hy|⟨p,t,hp,hq,he,ht⟩
  · exact .inl (hy.trans hl')
  exact .inr ⟨p,t,hp.trans hl',hq,he,ht⟩

theorem stable_zero : Stable (fun _ => []) z := fun _ _ => initialPanel

theorem Panel.Stable.row (h : Stable S u) : Row S u := (h entrance (fun _ => trivial)).row



structure LocalContext (P A : Mat) (d : Nat) (F : T → T) (u : T) : Prop where
  lim : ∀ {x}, x ≠ z → cof x = .omega → ∀ n,
    cof (F x) = .omega ∧ fs (F x) (natT n) = F (fs x (natT n))
  use : ∀ {R v}, Stable R v → v ≤ u → isOT (F v) = true →
    Known P (A ++ panel d (R d)) (F v)

def Local (S : Nat → Mat) (u : T) := ∀ {d P A F} {D : trio.State}, LocalContext P A d F u →
  D.1 = A ++ panel d (S d) → Roots D.1 (F u) → Scheme.Solved P (Known P) D (F u)

theorem build (h : Row S u) (hl : Local S u) : Stable S u := by
  intro W ha
  refine ⟨h,?_⟩
  · intro d c hc P b s hb hs ho
    let D : trio.State := ⟨_,hs⟩
    let F := fun y => c.val b (node 0 (amount y))
    have ctx : LocalContext P (c.leftM P) d F u := by
      constructor
      · intro y hn hy n
        have hco : cof (amount y) = .omega := by rw [amount,cof_app _ hn,hy]
        have hm := omega_psi one hco n
        rw [amount,fs_app _ hn] at hm
        have hv := c.lim b (x:=node 0 (amount y)) (by simp [node]) hm.1 n
        refine ⟨hv.1,?_⟩
        unfold F
        rw [hv.2,node,show idx 0 = one from rfl,amount,hm.2];rfl
      intro R v hr hv hot
      have hle : node 0 (amount v) ≤ node 0 (amount u) := by
        rcases hv.eq_or_lt with he|he
        · rw [he]
        exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr he⟩)).le
      exact ((hr W (Admits.lower ha hv)).holds d).known (W.lower hc hle) s hb hot
    have hpre := panel_pre (h.pre d)
    have hr : Roots D.1 (F u) := (c.data s hpre hs ho).2.2
    exact close hpre s hs (hl (D:=D) ctx (Spire.ctx _ _ _) hr)

theorem Panel.Stable.iterate (h : Stable S u) {M : Nat → Mat}
    (f : ∀ {R v}, Stable R v → Stable (fun d => R d ++ M d) (app v x)) (n : Nat) :
    Stable (times S M n) (app u (mulT x n)) := by
  induction n with
  | zero =>
    have he : times S M 0 = S := by
      funext d;simp [times,many]
    rw [he,mulT,app_z_right];exact h
  | succ n ih =>
    have he : times S M (n+1) = fun d => times S M n d ++ M d := by
      funext d;simp [times,many,List.range_succ]
    have hs (k : Nat) : mulT x (k+1) = app (mulT x k) x := by
      induction k with
      | zero => simp [mulT]
      | succ k hk =>
        change app x (mulT x (k+1)) = app (app x (mulT x k)) x
        rw [hk,app_assoc]
    rw [he,hs,← app_assoc];exact f ih


structure Solid (U : Nat → Mat) (v : T) : Prop where
  entry : Entry U v
  insert : ∀ {S u}, Stable S u → Stable (attach S U) (app u (node 1 v))

namespace Solid
theorem empty : Solid (fun _ => []) z :=
  ⟨Entry.empty,fun h => Panel.stable_next h⟩

open Entry (fill form)
open BMRank (rank)
variable (g : Solid U v)
include g
theorem add_tree (ht : Tree D.1 x) : ∀ {S u}, Stable S u → Stable (attach S (fill U D.1)) (app u (node 1 (app v x))) := by
  have ge := g.entry
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro S u h
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      have he : fill U [] = U := by funext d;simp [fill,lift_nil]
      rw [hm,he,hx,app_z_right];exact g.insert h
    apply build (ge.add_tree (D:=D) ht h.row)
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
        rw [hd,panel,attach,← List.append_assoc,← List.append_assoc,ge.repeat_cell _ ht hm hz]
        simp [N,panel,times]
      have hh := h.iterate (M:=fun i => cell (fill U N) (i+1)) (x:=node 1 (app v y))
        (fun g => (ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht') g) (n+2)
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
    have hh := (ih B (BMRank.rank_lt_iff.mp hB) hN) h
    have hot := (omega_ot hr.ot (hf 0).1 (n+1)).1
    rw [(hf _).2,fs_app _ hx,node,(hs _).2,fs_app _ hx'] at hot ⊢
    rw [← form]
    exact ctx.use hh ((app_lt_app_left_iff _).mpr
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr hlt⟩))).le hot

#print axioms add_tree
end Solid
end Pocket
end Ytosk.Inverse.Vault

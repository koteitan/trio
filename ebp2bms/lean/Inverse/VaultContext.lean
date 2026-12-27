import Inverse.VaultRepeat

/-! # One induction for rows at the root and rows inside another marked node -/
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

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

variable {F : T → T}

structure Context (P A : Mat) (d : Nat) (F : T → T) (u : T) : Prop where
  lim : ∀ {x}, x ≠ z → cof x = .omega → ∀ n,
    cof (F x) = .omega ∧ fs (F x) (natT n) = F (fs x (natT n))
  use : ∀ {R v}, Row R v → v ≤ u → isOT (F v) = true →
    Known P (A ++ panel d (R d)) (F v)

def Local (S : Nat → Mat) (u : T) := ∀ {d P A F} {D : trio.State}, Context P A d F u →
  D.1 = A ++ panel d (S d) → Roots D.1 (F u) → Scheme.Solved P (Known P) D (F u)

theorem build (hp : ∀ d, Prefix (d+1) (S d) u) (ht : ∀ d, liftBy 1 (S d) = S (d+1))
    (hh : High (amount u)) (hl : Local S u) : Row S u := by
  refine ⟨hp,ht,hh,?_,?_⟩
  · intro d a' hle c hc P b s hb hs ho
    let D : trio.State := ⟨_,hs⟩
    let F := fun y => c.val b (node 0 (amount y))
    have ctx : Context P (c.leftM P) d F u := by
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
      have hle' : amount v ≤ a'.bound := by
        apply le_trans _ hle
        rcases hv.eq_or_lt with h|h
        · rw [h]
        exact ((app_lt_app_left_iff _).mpr h).le
      exact (hr.base a' hle').known hc s hb hot
    have hpre := panel_pre (hp d)
    have hr : Roots D.1 (F u) := (c.data s hpre hs ho).2.2
    exact close hpre s hs (hl (D:=D) ctx (Spire.ctx _ _ _) hr)
  intro P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have ctx : Context P P 1 (initial.val b) u := by
    refine ⟨fun hn hy n => initial.val_lim b hn hy n,?_⟩
    intro R v hr _ hot hst
    have hh := hr.outer s hb hst hot
    exact ⟨hh.seed.tree,hh.range⟩
  have hr : Roots D.1 (initial.val b u) :=
    ((Scope.root initial).data s (hp 1) hs ho).2.2
  exact close (c:=Scope.root initial) (hp 1) s hs (hl (D:=D) ctx rfl hr)

def times (S : Nat → Mat) (M : Nat → Mat) (n d : Nat) := S d ++ many (M d) n

theorem iterateRows (h : Row S u) {M : Nat → Mat}
    (f : ∀ {R v}, Row R v → Row (fun d => R d ++ M d) (app v x)) (n : Nat) :
    Row (times S M n) (app u (mulT x n)) := by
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

#print axioms build
end Row
end Ytosk.Inverse.Vault

import Inverse.VaultBranch

/-! # Comparing cofinal subsequences between consecutive matrix expansions -/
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

open BMRank (rank)
open Mountain (Between Cargo weight)
variable {m : Arbor.Count} {S U : Cargo}

structure Span (d : Nat) (g : T) (R : Mat) (y : T) : Prop where
  limit : cof y = .omega
  move : ∀ n, ∃ j M, n < j ∧ Body g (idx 0) (d+1) M (fs y (natT j)) ∧
    ∃ i, n ≤ i ∧ ∀ P, Between (P ++ block 0 d R) (P ++ block 0 d M) i

theorem wall (h : Wall g (idx 0) (d+1) R y) : Span d g R y := by
  refine ⟨h.limit,fun n => ?_⟩
  obtain ⟨j,M,hj,ht,_,i,hi,he⟩ := h.move n
  refine ⟨j,M,by omega,ht,i,hi,fun P => ?_⟩
  have hh := he (P ++ [(d,1,0)])
  rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append] at hh
  exact hh

theorem band (h : Band g m 0 U S) :
    Span d g (train (d+1) 1 m S ++ [(d+1,2,1)]) (app (weight U) Lift.W) := by
  refine ⟨by rw [cof_app _ (by decide)];rfl,fun n => ?_⟩
  obtain ⟨L,x,he,hr,_⟩ := h.piece d n
  rw [Nat.zero_add n] at hr
  refine ⟨n+2,L,by omega,hr.body,n,le_rfl,fun P => ?_⟩
  have hh := h.between P d n
  rw [he] at hh
  simpa [unit,train,block,List.append_assoc] using hh

theorem ridge (g : T) (m : Arbor.Count) (k : Nat) : Span d g (face (d+1) 0 m k) (snow m k) := by
  cases k with
  | succ k =>
    rw [snow_step,snow,← load_eq,face_next,face_train]
    exact band (snow_band g 0 m k)
  | zero =>
    refine ⟨by rw [snow_zero,amount_inc,cof_app _ (show Ramp.ridge ≠ z by decide)];rfl,fun n => ?_⟩
    obtain ⟨_,hr⟩ := runs g m d 0 n
    refine ⟨n+2,Arbor.chain (d+1) 1 (inc m) ++ rises (d+1) 2 (inc m) [] n,by omega,?_,n,le_rfl,fun P => ?_⟩
    · rw [snow_fs,show n+1 = 0+1+n by omega];exact hr.body
    simpa [rises_next,unit,block,Mountain.row] using between P d 0 m n

theorem span_solved (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (h : Span d g R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  let t := c.val b (node 0 y)
  have hl := omega_psi one h.limit
  have hv := c.lim b (x:=node 0 y) (by simp [node]) (hl 0).1
  have hc : cof t = .omega := (hv 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n < j ∧ rank (trio.step D n) ≤ rank E ∧
      rank E < rank D ∧ Known P E.1 (fs t (natT j)) ∧ Tree E.1 (fs t (natT j)) := by
    obtain ⟨j,M,hj,ht,i,hi,he⟩ := h.move n
    obtain ⟨E,he',h₁,h₂⟩ := Between.state (R := c.leftM P ++ block 0 d M)
      (n := i) hn (by rw [hd];exact he _)
    have hh : Known P E.1 (fs t (natT j)) := by
      have ho := (omega_ot hr.ot hc j).1
      have hg : fs (node 0 y) (natT j) = node 0 (fs y (natT j)) := (hl _).2
      unfold t
      rw [(hv _).2,hg] at ho ⊢
      rw [he']
      have hu := Spire.inner_ot c (b:=b) (x:=node 0 (fs y _)) ho
      have hy := isOT_arg (Spire.inner_ot c (b:=b) (x:=node 0 y) hr.ot)
      exact (ih ht hu (omega_ot hy h.limit _).2).known hf s hb ho
    exact ⟨E,j,hj,(BMRank.le (expansion_reach D hi)).trans h₁,h₂,hh,(hh E.2).1⟩
  apply Scheme.solved_of_cover _ hn
  · intro n
    obtain ⟨E,j,_,h₁,h₂,hg,ht⟩ := pick n
    exact ⟨E,h₁,h₂,_,hg,ht.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro n
    obtain ⟨E,j,_,h₁,_,_,ht⟩ := pick n
    obtain ⟨B,k,hk,_,hh,_,hu⟩ := pick j
    exact ⟨B,h₁.trans_lt ((Woods.tree_lt ht hu).mpr (Nested.increasing hc hk)),hh,_,hu,
      (omega_ot hr.ot hc k).2⟩
  intro u hu hlu
  obtain ⟨n,hg⟩ := Normal.omega_above hr.ot hc hu hlu
  obtain ⟨E,j,hj,_,hh,_,ht⟩ := pick (n+1)
  exact ⟨E,hh,_,ht,hg.trans (Nested.increasing hc hj)⟩

#print axioms span_solved
#print axioms ridge
end Ytosk.Inverse.Vault


import Inverse.VaultBase

/-! # Cofinal estimates with three extra copies and moving countable tails -/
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

theorem diag {F : T → T} {m l : T} (h : Chain F m l) (f : Front) (b : T) (hd : DiagAt a y u x) (v : T) :
    DiagAt a y u (f.val b (F x)) ∧ fsD (f.val b (F x)) v = f.val b (F (fsD x v)) := by
  induction h generalizing x with
  | root _ =>
    have h₁ := hd.append f.stop hd.ne_z
    have hm : DiagAt a y u (Low.part (f.term x)) := .arg h₁.ne_z h₁.not_succ h₁
    have hx : Low.part (f.term x) ≠ z := by simp [Low.part]
    have h₂ := hm.append b hx
    refine ⟨.arg h₂.ne_z h₂.not_succ h₂,?_⟩
    rw [id_eq,Front.val,Low.val,fsD_psi h₂.ne_z h₂.not_succ,fsD_app b hx,Low.part,
      Front.term,fsD_psi h₁.ne_z h₁.not_succ,fsD_app f.stop hd.ne_z];rfl
  | @child F p w _ _ _ _ _ _ ih =>
    have hh := hd.append (app p w) hd.ne_z
    have hx : DiagAt a y u (node 0 (app (app p w) x)) := .arg hh.ne_z hh.not_succ hh
    refine ⟨(ih hx).1,?_⟩
    dsimp only
    rw [(ih hx).2,node,fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z];rfl

theorem sequence (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b x)) (hn : D.1 ≠ []) (h : SuccPath x)
    (kids : ∀ n, ∃ j N, n < j ∧ expand D.1 (n+2) = c.leftM P ++ N ∧
      Good a' N (fs x (natT j))) : Scheme.Solved P (Known P) D (c.val b x) := by
  have hh := (c.lim b h.ne_z' h.cof 0).1
  apply Scheme.solved_seq hn hr hh _ known_ind
  intro n
  obtain ⟨j,N,hj,he,hw⟩ := kids n
  have ho := omega_ot hr.ot hh j
  refine ⟨_,?_,ho.1,(Nested.increasing hh hj).le,ho.2⟩
  rw [he,(c.lim b h.ne_z' h.cof j).2]
  apply hw.known hf s hb
  rw [← (c.lim b h.ne_z' h.cof j).2]
  exact ho.1

theorem sequence3 (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b x)) (hn : D.1 ≠ []) (h : SuccPath x)
    (kids : ∀ n, ∃ j N, n < j ∧ expand D.1 (n+3) = c.leftM P ++ N ∧
      Good a' N (fs x (natT j))) : Scheme.Solved P (Known P) D (c.val b x) := by
  have hh := (c.lim b h.ne_z' h.cof 0).1
  apply Fan.solved_seq hn hr hh _ known_ind
  intro n
  obtain ⟨j,N,hj,he,hw⟩ := kids n
  have ho := omega_ot hr.ot hh j
  refine ⟨_,?_,ho.1,(Nested.increasing hh hj).le,ho.2⟩
  rw [he,(c.lim b h.ne_z' h.cof j).2]
  apply hw.known hf s hb
  rw [← (c.lim b h.ne_z' h.cof j).2]
  exact ho.1

theorem moving (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (hc : Changing g (idx 0) (d+1) A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0))
    (hd : D.1 = c.leftM P ++ block 0 d (A ++ liftBy e M)) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hl := omega_psi one hc.limit
  have hv := c.lim b (x:=node 0 y) (by simp [node]) (hl 0).1
  have he (N : Mat) : c.leftM P ++ block 0 d (A ++ liftBy e N) =
      c.leftM P ++ block 0 d A ++ liftBy e N := by simp [block]
  refine Fan.moving_solved ⟨hc.pos,(hv 0).1,?_⟩ ht hm hz (hd.trans (he M)) hr known_ind
  intro n N hn
  have hot := (omega_ot hr.ot (hv 0).1 (n+2)).1
  have hg : fs (node 0 y) (natT (n+2)) = node 0 (fs y (natT (n+2))) := (hl _).2
  rw [(hv _).2,hg] at hot ⊢
  rw [← he]
  have hu := Spire.inner_ot c hot
  have hy := isOT_arg (Spire.inner_ot c (b:=b) (x:=node 0 y) hr.ot)
  exact (ih (hc.move n hn) hu (omega_ot hy hc.limit _).2).known hf s hb hot

theorem active (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (h : Active g 0 d M y) (hd' : D.1 = c.leftM P ++ M) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,_,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  have hn : node 0 y ≠ z := by simp [node]
  have hw := (diag (a'.chain hf) c.f b hd z).1
  apply Fan.solved_seq (by obtain ⟨_,_,he,_⟩ := hg;rw [hd',he];simp) hr hw.cof_omega _ known_ind
  intro n
  obtain ⟨j,hj,R,hR,he⟩ := hu n
  have hlo := hw.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) (Nat.le_of_succ_le hj))
  obtain ⟨ho',hhi⟩ := fsD_seed hseed hw hr.ot j
  have he' : fsD (c.val b (node 0 y)) (gamS (idx k) t (node k v) j) =
      c.val b (node 0 (fsD y (Normal.index k t v j))) := by
    unfold Scope.val
    rw [(diag (a'.chain hf) c.f b hd _).2,node,fsD_psi hy hns];rfl
  unfold Scope.val at he'
  rw [he'] at hlo ho' hhi
  have hh := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hh
  have hv := ((psi_lt_psi_z_iff.mp hh).resolve_left (lt_irrefl _)).2
  rw [hd',he]
  refine ⟨_,?_,ho',hlo,hhi.1⟩
  obtain ⟨_,_,rfl,hg',hot⟩ := hR
  exact (ih hg'.body hot hv).known hf s hb ho'

theorem tip (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (h : Tip g 0 d R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  obtain ⟨L,v,rfl,hv,he⟩ := h
  have hn : app v one ≠ z := fun e => (show one ≠ z by decide) (app_eq_z e).2
  have hx : SuccPath (node 0 (app v one)) := .base hn (isSucc_succ _)
  have ho := Spire.inner_ot c (b:=b) (x:=node 0 (app v one)) hr.ot
  have hu := ih hv (ot_prefix ho) (lt_succ_self _)
  apply sequence hf s hb hr (by rw [hd];simp [block]) hx
  intro n
  refine ⟨n+2,_,by omega,by rw [hd,he],?_⟩
  rw [node,fs_succ_arg]
  exact hu.copies (pre hv) _

theorem repeat_seq (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (h : Repeating g (idx 0) (d+1) R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hp : SuccPath (node 0 y) := .arg h.1.ne_z' h.1.not_succ h.1
  have ho := Spire.inner_ot c (b:=b) (x:=node 0 y) hr.ot
  apply sequence3 hf s hb hr (by rw [hd];simp [block]) hp
  intro n
  obtain ⟨j,Q,hj,hq,_,he⟩ := h.2 n
  have hh := (omega_ot ho hp.cof j).1
  refine ⟨j,block 0 d Q,by omega,?_,?_⟩
  · rw [hd,block,← List.singleton_append,← List.append_assoc,he,List.append_assoc,
      List.singleton_append];rfl
  rw [node,(omega_psi _ h.1.cof _).2] at hh ⊢
  exact ih hq hh (omega_ot (isOT_arg ho) h.1.cof _).2

#print axioms active
#print axioms tip
#print axioms repeat_seq
end Ytosk.Inverse.Vault


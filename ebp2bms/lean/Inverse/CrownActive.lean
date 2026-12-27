import Inverse.CrownSolve

/-! # Positive diagonals, duplication and repetitions under two outer nodes -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
variable {f : Front}

theorem active (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b (node 0 y))) (ih : Below y)
    (h : Active 0 2 M y) (hd' : D.1 = P ++ f.fixed ++ M) :
    Scheme.Solved P (Known P) D (f.val b (node 0 y)) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,_,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  have hn : node 0 y ≠ z := by simp [node]
  have h₁ := hd.append f.stop hn
  have hm : DiagAt u t (idx k) (Low.part (f.term (node 0 y))) := .arg h₁.ne_z h₁.not_succ h₁
  have hx : Low.part (f.term (node 0 y)) ≠ z := by simp [Low.part]
  have h₂ := hm.append b hx
  have hw : DiagAt u t (idx k) (f.val b (node 0 y)) := .arg h₂.ne_z h₂.not_succ h₂
  apply Scheme.solved_seq (by rw [hd'];simp [s.seed.atomic.1]) hr hw.cof_omega _ known_ind
  intro n
  obtain ⟨j,hj,R,hR,he⟩ := hu n
  have hlo := hw.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) hj)
  obtain ⟨ho',hhi⟩ := fsD_seed hseed hw hr.ot j
  have he' : fsD (f.val b (node 0 y)) (gamS (idx k) t (node k v) j) =
      f.val b (node 0 (fsD y (index k t v j))) := by
    rw [Front.val,Low.val,fsD_psi h₂.ne_z h₂.not_succ,fsD_app b hx,Low.part,
      Front.term,fsD_psi h₁.ne_z h₁.not_succ,fsD_app f.stop hn,node,fsD_psi hy hns];rfl
  rw [he'] at hlo ho' hhi
  have hh := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hh
  have hv := ((psi_lt_psi_z_iff.mp hh).resolve_left (lt_irrefl _)).2
  rw [hd',he]
  refine ⟨_,?_,ho',hlo,hhi.1⟩
  obtain ⟨_,_,rfl,hg',hot⟩ := hR
  exact (ih hg'.body hot hv).known hf s hb ho'

theorem tip (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b (node 0 y))) (ih : Below y)
    (h : Tip 0 2 R y) (hd : D.1 = P ++ f.fixed ++ block 0 2 R) :
    Scheme.Solved P (Known P) D (f.val b (node 0 y)) := by
  obtain ⟨L,v,rfl,hv,he⟩ := h
  have hn : app v one ≠ z := fun e => (show one ≠ z by decide) (app_eq_z e).2
  have hx : SuccPath (node 0 (app v one)) := .base hn (isSucc_succ _)
  have ho := isOT_app_right (isOT_arg (isOT_app_right (isOT_arg hr.ot)))
  have hu := ih hv (ot_prefix ho) (lt_succ_self _)
  apply sequence hf s hb hr (by rw [hd];simp [block]) hx
  intro n
  refine ⟨n+2,_,by omega,by rw [hd,he],?_⟩
  rw [node,fs_succ_arg]
  exact hu.copies (pre hv) _

theorem repeat_seq (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b (node 0 y))) (ih : Below y)
    (h : Repeating (idx 0) 3 R y) (hd : D.1 = P ++ f.fixed ++ block 0 2 R) :
    Scheme.Solved P (Known P) D (f.val b (node 0 y)) := by
  have hp : SuccPath (node 0 y) := .arg h.1.ne_z' h.1.not_succ h.1
  have ho := isOT_app_right (isOT_arg (isOT_app_right (isOT_arg hr.ot)))
  apply sequence hf s hb hr (by rw [hd];simp [block]) hp
  intro n
  obtain ⟨j,Q,hj,hq,_,he⟩ := h.2 n
  have hh := (omega_ot ho hp.cof j).1
  refine ⟨j,block 0 2 Q,by omega,?_,?_⟩
  · rw [hd,block,← List.singleton_append,← List.append_assoc,he,List.append_assoc,
      List.singleton_append];rfl
  rw [node,(omega_psi _ h.1.cof _).2] at hh ⊢
  exact ih hq hh (omega_ot (isOT_arg ho) h.1.cof _).2

#print axioms active
#print axioms tip
#print axioms repeat_seq
end Ytosk.Inverse.Crown


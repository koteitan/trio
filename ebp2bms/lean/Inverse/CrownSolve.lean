import Inverse.CrownRead

/-! # Induction on the normalized argument of the inner index-one node -/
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

def Below (y : T) := ∀ {R v}, Body (idx 0) 3 R v → isOT (node 0 v) = true →
  v < y → Good (block 0 2 R) (node 0 v)

def Known (P M : Mat) (t : T) := standard M → Covered P M t

theorem known_ind : Scheme.Induct (Known P) D := fun E _ _ h _ => (h E.2).1

theorem Good.known (hw : Good M x) (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (ho : isOT (f.val b x) = true) : Known P (P ++ f.fixed ++ M) (f.val b x) := by
  rw [List.append_assoc]
  intro hs
  have hh := hw f hf s hb hs ho
  exact ⟨hh.seed.tree,hh.range⟩

theorem close (hp : Prefix 2 M x) (s : After.Base P b) (hs : standard (P ++ (f.fixed ++ M)))
    (hh : Scheme.Solved P (Known P) ⟨_,hs⟩ (f.val b x)) :
    After.Closed P (P ++ (f.fixed ++ M)) (f.arg b x) := by
  let D : trio.State := ⟨_,hs⟩
  have hseed := (Spire.Scope.root f).seed s hp hh.1
  refine ⟨hseed,?_⟩
  intro B hc' hp' hu
  rcases (Criterion.lex_le (A:=B) (B:=D) hu).eq_or_lt with e'|e'
  · rw [Common.injective e']
    exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hseed.seed.argOT⟩
  obtain ⟨C,h₁,_,_,h',_⟩ := hh.2 B hc'.1 hp' e'
  exact (h' C.2).2 B hc' hp' (Criterion.not_lex h₁)

theorem outer_path (f : Front) (b : T) (h : SuccPath x) : SuccPath (f.val b x) := by
  have ht := h.append f.stop
  have hu : SuccPath (Low.part (f.term x)) := .arg ht.ne_z' ht.not_succ ht
  have hv := hu.append b
  exact .arg hv.ne_z' hv.not_succ hv

theorem sequence (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b x)) (hn : D.1 ≠ []) (h : SuccPath x)
    (kids : ∀ n, ∃ j N, n < j ∧ expand D.1 (n+2) = P ++ f.fixed ++ N ∧
      Good N (fs x (natT j))) : Scheme.Solved P (Known P) D (f.val b x) := by
  have hh := outer_path f b h
  apply Scheme.solved_seq hn hr hh.cof _ known_ind
  intro n
  obtain ⟨j,N,hj,he,hw⟩ := kids n
  have ho := omega_ot hr.ot hh.cof j
  refine ⟨_,?_,ho.1,(hh.fs_mono_nat' hj).le,ho.2⟩
  rw [he,(f.val_lim b h.ne_z' h.cof j).2]
  apply hw.known hf s hb
  rw [← (f.val_lim b h.ne_z' h.cof j).2]
  exact ho.1

theorem moving (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b (node 0 y))) (ih : Below y)
    (hc : Changing (idx 0) 3 A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0))
    (hd : D.1 = P ++ f.fixed ++ block 0 2 (A ++ liftBy e M)) :
    Scheme.Solved P (Known P) D (f.val b (node 0 y)) := by
  have hl := omega_psi one hc.limit
  have hv := f.val_lim b (x:=node 0 y) (by simp [node]) (hl 0).1
  have he (N : Mat) : P ++ f.fixed ++ block 0 2 (A ++ liftBy e N) =
      P ++ f.fixed ++ block 0 2 A ++ liftBy e N := by simp [block]
  refine Scheme.moving_solved ⟨hc.pos,(hv 0).1,?_⟩ ht hm hz (hd.trans (he M)) hr known_ind
  intro n N hn
  have hot := (omega_ot hr.ot (hv 0).1 (n+1)).1
  have hg : fs (node 0 y) (natT (n+1)) = node 0 (fs y (natT (n+1))) := (hl _).2
  rw [(hv _).2,hg] at hot ⊢
  rw [← he]
  have hu := isOT_app_right (isOT_arg (isOT_app_right (isOT_arg hot)))
  have hy := isOT_arg (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg hr.ot))))
  exact (ih (hc.move n hn) hu (omega_ot hy hc.limit _).2).known hf s hb hot

#print axioms sequence
#print axioms moving
end Ytosk.Inverse.Crown


import Inverse.NormalActive

/-! # Evaluations and cofinal bounds for standard matrices on a positive diagonal -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft
open Stack (Tree Roots)
open Groups (liftBy lift_shift)
open Principal (standard)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem Active.root (h : Active r d M y) (ho : isOT (wrap b (node r y)) = true) :
    cof (wrap b (node r y)) = .omega ∧ ∀ n, ∃ R w, Piece r d R w ∧
    (∀ P, expand (P ++ M) (n+2) = P ++ R) ∧
    isOT (wrap b (node r w)) = true ∧
    fs (wrap b (node r y)) (natT n) ≤ wrap b (node r w) ∧ wrap b (node r w) < wrap b (node r y) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  have hn : node r y ≠ z := by simp [node]
  have hb := hd.append b hn
  have hw : DiagAt u t (idx k) (wrap b (node r y)) := .arg hb.ne_z hb.not_succ hb
  refine ⟨hw.cof_omega,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  refine ⟨R,_,hr,he,?_⟩
  have hlo := hw.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) hj)
  obtain ⟨ho',hhi⟩ := fsD_seed hseed hw ho j
  have he' : fsD (wrap b (node r y)) (gamS (idx k) t (node k v) j) =
      wrap b (node r (fsD y (index k t v j))) := by
    rw [wrap,fsD_psi hb.ne_z hb.not_succ,fsD_app b hn,node,fsD_psi hy hns];rfl
  rw [he'] at hlo ho' hhi
  exact ⟨ho',hlo,hhi.1⟩

theorem combine (hf : Before 1 L x) (hg : Piece r 1 M y)
    (ho : isOT (wrap (app b x) (node r y)) = true) :
    Records 1 (L++M) (app x (node r y)) := by
  apply hf hg.record
  have hh := isOT_arg ho
  rw [app_assoc] at hh
  exact isOT_app_right hh

theorem roots (h : After.Base P b) (hf : Before 1 L x) (hg : Piece r 1 M y)
    (hs : standard (P ++ L ++ M)) (ho : isOT (wrap (app b x) (node r y)) = true) :
    Snoc.arg (P ++ L ++ M) = app (app b x) (node r y) ∧
    Roots (P ++ L ++ M) (wrap (app b x) (node r y)) := by
  have hn : L ++ M ≠ [] := by obtain ⟨_,_,rfl,_⟩ := hg; simp
  have hr := combine hf hg ho
  rw [List.append_assoc] at hs ⊢
  rw [wrap,app_assoc] at ho ⊢
  exact hr.roots h.seed h.eq hn hs ho

theorem value (h : After.Base P b) (hf : Before 1 L x) (hg : Piece r 1 M y)
    (hs : standard (P ++ L ++ M)) (ho : isOT (wrap (app b x) (node r y)) = true) :
    evaluate (P ++ L ++ M) = wrap (app b x) (node r y) :=
  (roots h hf hg hs ho).2.value hs.1 hs.2

theorem bounds (h : After.Base P b) (hf : Before 1 L x) (hg : Active r 1 M y)
    (hs : standard (P ++ L ++ M)) (ho : isOT (wrap (app b x) (node r y)) = true) :
    Remaining.At (P ++ L ++ M) := by
  have he := value h hf hg.1 hs ho
  refine ⟨by rw [he];exact ho,?_⟩
  intro n
  obtain ⟨R,w,hr,hx,hw,hl,hu⟩ := (hg.root ho).2 n
  have hs' : standard (P ++ L ++ R) := by
    rw [← hx]
    exact ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  refine ⟨n+2,le_rfl,?_⟩
  rw [hx,he,value h hf hr hs' hw]
  exact ⟨hl,hu⟩

theorem ready {D : trio.State} (h : After.Base P b) (hf : Before 1 L x) (hg : Active r 1 M y)
    (hd : D.1 = P ++ L ++ M) (ho : isOT (wrap (app b x) (node r y)) = true)
    (ih : Earlier D) : Snoc.Ready D.1 := by
  have hs : standard (P ++ L ++ M) := hd ▸ D.2
  obtain ⟨ha,hr⟩ := roots h hf hg.1 hs ho
  have he := value h hf hg.1 hs ho
  have hb := bounds h hf hg hs ho
  have hn : (P ++ L ++ M) ≠ [] := by simp [h.seed.atomic.1]
  rw [← hd] at ha hr he hb hn
  refine ⟨?_,by rw [ha];exact isOT_arg ho⟩
  rw [← he] at hr
  refine .node (fun n => evaluate (expand D.1 n)) D.2.1 D.2.2 hr
    (fun n _ => ih (trio.step D n) (.single ⟨hn,_,rfl⟩)) ?_ ?_
  · intro i _
    obtain ⟨n,hn',_,hl⟩ := hb.2 i
    have hs' : trio.Rel (trio.step D n) D := ⟨hn,n,rfl⟩
    exact lt_of_le_of_lt (Remaining.prefix_le (fun B h => certified_local (ih B h)) hs'
      (expansion_reach D (show i ≤ n by omega))) hl
  intro t ht hl
  have hc : cof (evaluate D.1) = .omega := by rw [he];exact (hg.root ho).1
  obtain ⟨i,hi⟩ := fs_cof_omega _ hb.1 hc _ ht hl
  obtain ⟨j,_,hj,_⟩ := hb.2 i
  exact ⟨j,hi.le.trans hj⟩

#print axioms Active.root
#print axioms bounds
#print axioms ready
end Ytosk.Inverse.Normal

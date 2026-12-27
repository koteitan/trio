import Inverse.NormalRepeat

/-! # Cofinal sequences of represented matrices -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D : trio.State}

theorem solved_seq (hn : D.1 ≠ []) (hr : Roots D.1 y) (hc : cof y = .omega)
    (h : ∀ n, ∃ t, Rep P b (expand D.1 (n+2)) t ∧ isOT t = true ∧
      fs y (natT n) ≤ t ∧ t < y) (ih : Induct P b D) : Solved P b D y := by
  have hh (n : Nat) : ∃ t, Tree (trio.step D (n+2)).1 t ∧ fs y (natT n) ≤ t ∧ t < y := by
    obtain ⟨t,ht,ho,hl⟩ := h n
    exact ⟨t,ih (trio.step D (n+2)) (BMRank.decrease ⟨hn,_,rfl⟩) ht ho,hl⟩
  apply solved_of_cover _ hn
  · intro n
    obtain ⟨v,hv,ho,_⟩ := h n
    exact ⟨trio.step D (n+2),BMRank.le (expansion_reach D (by omega)),
      BMRank.decrease ⟨hn,_,rfl⟩,v,hv,ho⟩
  have hd (n : Nat) : Certified (trio.step D n).1 ∧ evaluate (trio.step D n).1 < y := by
    obtain ⟨t,ht,_,hl⟩ := hh n
    have hx := expansion_reach D (by omega : n ≤ n+2)
    have hg := ht.path _ rfl hx
    refine ⟨hg,?_⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hx with he|he
    · rw [← he,ht.eval];exact hl
    exact ((Woods.tree_lt hg ht).mp (BMRank.rank_lt_iff.mpr he)).trans hl
  refine .node (fun n => evaluate (trio.step D n).1) D.2.1 D.2.2 hr
    (fun n _ => (hd n).1) (fun n _ => (hd n).2) ?_
  intro t ht hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot hc _ ht hl
  obtain ⟨v,hv,hh,_⟩ := hh n
  exact ⟨n+2,hn.le.trans (hh.trans_eq hv.eval.symm)⟩

theorem seq_root (_hf : Outer L x) (hd : D.1 = P ++ L ++ block r 1 R)
    (hr : Roots D.1 (wrap (app b x) (node r y))) (hs : SuccPath (node r y))
    (h : ∀ n, ∃ j, n < j ∧ Rep P b (expand D.1 (n+2))
      (wrap (app b x) (fs (node r y) (natT j))))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) (node r y)) := by
  have ht := hs.append (app b x)
  have hu : SuccPath (wrap (app b x) (node r y)) := .arg ht.ne_z' ht.not_succ ht
  apply solved_seq (by rw [hd];simp [block]) hr hu.cof _ ih
  intro n
  obtain ⟨j,hj,hg⟩ := h n
  have he : fs (wrap (app b x) (node r y)) (natT j) = wrap (app b x) (fs (node r y) (natT j)) := by
    rw [wrap,(omega_psi _ ht.cof _).2,fs_app _ hs.ne_z'];rfl
  rw [← he] at hg
  have ho := omega_ot hr.ot hu.cof j
  exact ⟨_,hg,ho.1,(hu.fs_mono_nat' hj).le,ho.2⟩

theorem Tip.solved (hf : Outer L x) (h : Tip r 1 R y) (hd : D.1 = P ++ L ++ block r 1 R)
    (hr : Roots D.1 (wrap (app b x) (node r y))) (ih : Induct P b D) :
    Solved P b D (wrap (app b x) (node r y)) := by
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  have ho := ot_prefix (isOT_app_right (isOT_arg hr.ot))
  apply seq_root hf hd hr (.base (fun h => (show one ≠ z by decide) (app_eq_z h).2)
    (isSucc_succ _)) _ ih
  intro n
  refine ⟨n+2,by omega,?_⟩
  rw [hd,he,node,fs_succ_arg,List.append_assoc,wrap,app_assoc]
  exact (hf.repeat hv ho _).rep

theorem Repeating.solved (hf : Outer L x) (h : Repeating (idx r) 2 R y)
    (hd : D.1 = P ++ L ++ block r 1 R) (hr : Roots D.1 (wrap (app b x) (node r y)))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) (node r y)) := by
  have hs : SuccPath (node r y) := .arg h.1.ne_z' h.1.not_succ h.1
  apply seq_root hf hd hr hs _ ih
  intro n
  obtain ⟨j,Q,hj,hq,_,he⟩ := h.2 n
  have hh := (omega_ot (isOT_app_right (isOT_arg hr.ot)) hs.cof j).1
  rw [node,(omega_psi _ h.1.cof _).2] at hh
  refine ⟨j,by omega,?_⟩
  rw [hd,block,← List.singleton_append,← List.append_assoc,he,List.append_assoc,
    List.singleton_append,node,(omega_psi _ h.1.cof _).2]
  exact hf.last hq hh

theorem Active.solved (hf : Outer L x) (hg : Active r 1 M y)
    (hd : D.1 = P ++ L ++ M) (hr : Roots D.1 (wrap (app b x) (node r y)))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) (node r y)) := by
  obtain ⟨hc,hh⟩ := hg.root hr.ot
  apply solved_seq _ hr hc _ ih
  · obtain ⟨_,_,he,_⟩ := hg.1
    rw [hd,he];simp
  intro n
  obtain ⟨R,w,hw,he,ho,hv⟩ := hh n
  rw [hd,he]
  exact ⟨_,hf.piece hw,ho,hv⟩

theorem cap_solved (hn : D.1 ≠ []) (ht : Tree D.1 y)
    (h : ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1)))) :
    Solved P b D y := by
  apply solved_of_cover ht hn
  intro n
  exact ⟨trio.step D (n+1),BMRank.le (expansion_reach D (by omega)),
    BMRank.decrease ⟨hn,_,rfl⟩,_,h _,(ht.child hn _).1.data.2.2.ot⟩

theorem Outer.leaf (s : After.Base P b) (hf : Outer L x)
    (hd : D.1 = P ++ L ++ [(1,1,0)]) (hr : Roots D.1 (wrap (app b x) (node 0 z)))
    (ih : Induct P b D) : Solved P b D (wrap (app b x) (node 0 z)) := by
  obtain ⟨_,hh⟩ := hf.full
  have hc : cof (app (app b x) (node 0 z)) = .big z := by
    rw [cof_app _ (by simp [node]),leaf_cof]; rfl
  have hs : SeedOK z (app (app b x) (node 0 z)) z (wrap b x) := by
    apply seedOK_of_lhd hr.ot hc (lt_irrefl' _) (ot_prefix hr.ot)
    · rw [fs_app _ (by simp [node]),leaf_fs,app_z_right]
    simpa using lhd_app (app b x) (lhd_zero (η := z) (by simp [node] : node 0 z ≠ z))
  have hn : D.1 ≠ [] := by rw [hd];simp
  suffices ht : Tree D.1 (wrap (app b x) (node 0 z)) ∧
      ∀ i, Rep P b (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) from
    cap_solved hn ht.1 ht.2
  apply cap_tree hd (.root hh) s hc hr hs hf.rep _ ih
  intro j ht
  rw [gamS,fs_app _ (by simp [node]),leaf_fs]
  exact ⟨_,_,_,_,hf,ht,rfl,rfl⟩

#print axioms Repeating.solved
#print axioms Outer.leaf
end Ytosk.Inverse.Normal

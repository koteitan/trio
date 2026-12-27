import Inverse.Cover

/-! # Certification by induction on BM4 for an arbitrary forest of psi_1 terms -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft Groups
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {P A L M N : Mat} {x y b : T} {d n : Nat} {F : T → T} {D : trio.State}

theorem by_fs (hs : standard N) (hr : Roots N y) (hc : cof y = .omega)
    (hh : ∀ n, Tree (expand N n) (fs y (natT n))) : Tree N y := by
  refine .node (fun n => fs y (natT n)) hs.1 hs.2 hr (fun n _ => hh n) ?_ ?_
  · intro n _
    exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
  intro t ht hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot hc _ ht hl
  exact ⟨n,hn.le⟩

theorem diagonal (ha : Atomic P) (h : Hole P b A d F)
    (hd : D.1 = cap A d) (hr : Roots D.1 (F (Om one))) (ih : Induction P b D) :
    Tree D.1 (F (Om one)) := by
  have hs : standard (cap A d) := hd ▸ D.2
  have hn : D.1 ≠ [] := by rw [hd]; simp [cap]
  have hk (n : Nat) : Tree (expand D.1 n) (F^[n] z) := by
    induction n with
    | zero =>
      rw [hd,h.expand_cap ha hs]; exact Tree.two (Interval.high_step 0)
    | succ n rec =>
      apply ih (trio.step D (n+1)) (BMRank.decrease ⟨hn,n+1,rfl⟩)
      · change Represents P b (expand D.1 _) _
        rw [hd,h.cap_step ha hs,← hd,Function.iterate_succ_apply']
        exact h.fill (.ground rec)
      rw [← (h.diagonal n).2]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [(h.diagonal n).1]; exact ⟨n,rfl⟩⟩).1
  refine .node (fun n => F^[n] z) D.2.1 D.2.2 hr (fun n _ => hk n) ?_ ?_
  · intro n _
    cases n with
    | zero =>
      obtain ⟨_,_,_,_,he⟩ := h.fill (Word.single (Word.nil (d+1)))
      change F (Om one) = _ at he
      rw [he]; exact z_lt_psi _ _ _
    | succ n =>
      change F^[n+1] z < F (Om one)
      rw [← (h.diagonal n).2]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [(h.diagonal n).1]; exact ⟨n,rfl⟩⟩).2
  intro t ht hl
  obtain ⟨n,hv⟩ := fs_cof_omega _ hr.ot (h.diagonal 0).1 _ ht hl
  rw [(h.diagonal n).2] at hv
  exact ⟨n+1,hv.le⟩

theorem inner_succ (h : Hole P b A d F) (hf : Full (d+1) L y)
    (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = A ++ (d,1,0)::L ++ liftBy (d+1) M)
    (hr : Roots D.1 (F (Low.part (app y x)))) (ih : Induction P b D) :
    Tree D.1 (F (Low.part (app y x))) := by
  have hn : D.1 ≠ [] := by rw [hd]; simp
  have hx := Groups.successor ht hm hz
  let u := app y (evaluate (expand M 1))
  rw [hx,← app_assoc] at hr ⊢
  have hc : cof (Low.part (app u one)) = .omega := cof_succ_arg _ _
  have he := h.fs_omega (by simp [Low.part] : Low.part (app u one) ≠ z) hc
  apply by_fs D.2 hr (he 0).1
  intro n
  apply ih (trio.step D n) (BMRank.decrease ⟨hn,n,rfl⟩)
  · change Represents P b (expand D.1 n) (fs (F (Low.part (app u one))) (natT n))
    rw [hd,duplicate _ hf ht hm hz,(he n).2,Low.part,fs_succ_arg]
    exact h.fill (Full.copies (hf.join (.ground (ht.child hm 1).1)) n).word
  exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [(he n).1]; exact ⟨n,rfl⟩⟩).1

theorem outer_succ (ha : Atomic P) (hf : Full 1 L y)
    (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M)
    (hr : Roots D.1 (psi z (app b (app y x)) z)) (ih : Induction P b D) :
    Tree D.1 (psi z (app b (app y x)) z) := by
  have hn : D.1 ≠ [] := by rw [hd]; simp [ha.1]
  change D.1 = graft (P ++ L) M at hd
  have hi : SInvX (graft (P ++ L) M) := hd ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hf.word.atomic ha) hi hm hz
  have hx : x = app (evaluate (expand M 0)) one := by
    rw [Groups.successor ht hm hz,expand_zero_last hm hz,expand_zero_last hm hz]
  rw [hx,← app_assoc,← app_assoc] at hr ⊢
  have hc := (ht.child hm 0).1
  let c := app b (app y (evaluate (expand M 0)))
  have hv : Tree (trio.step D 1).1 (psi z c z) := by
    apply ih _ (BMRank.decrease ⟨hn,1,rfl⟩)
    · change Represents P b (expand D.1 1) _
      rw [hd]
      rw [he]; simpa [graft,liftBy] using (Hole.root (b := b) (P := P) hf).fill (.ground hc)
    have ho := (fs_ot_lt hr.ot ⟨isOT_natT 1,by rw [cof_succ_arg]; exact ⟨1,rfl⟩⟩).1
    rw [fs_succ_arg,mulT,mulT,app_z_right,app_assoc] at ho
    exact ho
  have hh : Tree (graft (P++L) (expand M 0)) (psi z c z) := by
    change Tree (expand D.1 1) _ at hv
    rw [hd] at hv
    rw [he] at hv; simpa using hv
  apply by_fs D.2 hr (cof_succ_arg _ _)
  intro n
  rw [hd,fs_succ_arg]
  rw [app_assoc b y]
  exact Lift.copies_tree hh ⟨hh.data.2.2.ot,_,_,rfl⟩ (hd ▸ D.2.1) he n


theorem resolve (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Represents P b D.1 y) (ho : isOT y = true) : Tree D.1 y := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing y with
  | h D ih =>
    have step : Induction P b D := fun E hE _ => ih E (BMRank.rank_lt_iff.mp hE)
    have hr := (denotation s he h D.2 ho).1
    rcases focus h with ⟨hd,rfl⟩|⟨A,d,F,hf,h'⟩
    · rw [hd]; exact s.tree
    rcases h' with ⟨hd,rfl⟩|⟨M,x,ht,hm,hd,rfl⟩
    · exact diagonal s.atomic hf hd hr step
    by_cases hz : col M (M.length-1) = (0,0,0)
    · cases hf with
      | root hw => exact outer_succ s.atomic hw ht hm hz hd hr step
      | child hp hw => exact inner_succ hp hw ht hm hz hd hr step
    exact continuity hf ht hm hz hd hr step

theorem seed (s : Graft.Seed P b) (he : Snoc.arg P = b) (hw : Full 1 M x)
    (hs : standard (P ++ M)) (ho : isOT (psi z (app b x) z) = true) :
    Graft.Seed (P ++ M) (app b x) ∧ Snoc.arg (P ++ M) = app b x := by
  have hh := raw s he hw.word hs ho
  refine ⟨⟨hw.word.atomic s.atomic,resolve (D := ⟨_,hs⟩) s he ⟨_,_,hw.word,rfl,rfl⟩ ho,
    by rw [hh]; exact isOT_arg ho,?_⟩,hh⟩
  rw [hh,summands_app]
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact s.large _ hq
  clear hh hs ho
  suffices ∀ {i R y}, Full i R y → ∀ t ∈ summands y, Om one ≤ t from this hw _ hq
  intro i R y hf
  induction hf with
  | nil => simp [summands]
  | snoc hf ht ih =>
    rw [summands_app]
    intro t ht'
    rcases List.mem_append.mp ht' with hh|hh
    · exact ih _ hh
    rw [List.mem_singleton.mp hh]; exact Low.part_le _

theorem correct (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Represents P b D.1 y) (ho : isOT y = true) :
    evaluate D.1 = y ∧ BMRank.rank D = BMRank.value y :=
  ⟨(resolve s he h ho).eval,tree_rank (resolve s he h ho)⟩

#print axioms resolve
#print axioms seed
#print axioms correct
end Ytosk.Inverse.Woods

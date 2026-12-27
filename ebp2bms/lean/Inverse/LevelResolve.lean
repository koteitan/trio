import Inverse.LevelSpan
/-! # Expansion of the two possible endings of a nested forest -/
namespace Ytosk.Inverse.Levels
open T Relation Forest Graft Groups
open Stack (Tree Roots)
open Principal (standard)
variable {P A M N L : Mat} {x b : T} {d n : Nat} {F : T → T}

def cap (A : Mat) (d : Nat) := A ++ [(d,1,0)]

theorem Hole.expand_cap (h : Hole P b A d F) (ha : Atomic P)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) n = (List.range n).flatMap (fun j =>
      A.map (fun c => (c.1+j*d,c.2))) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨p,hp⟩ := h.seat hi ha List.take_left
  have hlen : (cap A d).length = A.length+1 := by simp [cap]
  have hl := hp.prev
  have hc : col (cap A d) A.length = (d,1,0) := Blocks.col_right _ [(d,1,0)] 0
  have he : (cap A d).length - 1 = A.length := by omega
  have ht : TRIO.srow (cap A d) ((cap A d).length - 1) = 1 := by rw [he,cap,Sibling.row]; rfl
  have hx : par (cap A d) (TRIO.srow (cap A d) ((cap A d).length - 1)) ((cap A d).length - 1) =
      some 0 := by rw [ht,he]; exact hp.parent_one hi (by omega) hc
  rw [expand_eq_gexp _ n (by omega) (fun e => by
    have := e.2.1; rw [he,← entry_eq,e1_of_col hc] at this; contradiction) hx, ht,he]
  have hg (k : Nat) : TRIO.gcopy (cap A d) 0 A.length d 0 k =
      A.map (fun c => (c.1+k*d,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < A.length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (cap A d) j = A[j] := by
      rw [← col_take _ hl,cap,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k*d,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col hc,TRIO.gexp,TRIO.gcopies,hg]

theorem Hole.cap_step (h : Hole P b A d F) (ha : Atomic P)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) (n+1) = A ++ liftBy d (expand (cap A d) n) := by
  rw [h.expand_cap ha hs,h.expand_cap ha hs,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map,lift_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

open Woods (move down same_copy tree_rank tree_lt cofinal_tree by_fs)
variable {r : Nat}
theorem repeat_step (A : Mat) (hw : Word (d+1) L x) (n : Nat) :
    expand (A ++ (d,r+1,0)::L ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,0)::L) := by
  let R := A ++ (d,r+1,0)::L
  let N := R ++ [(d+1,0,0)]
  have hl : R.length = A.length+1+L.length := by simp [R]; omega
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (d+1,0,0) := Blocks.col_right R [(d+1,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : A.length < R.length),show N.take R.length = R from List.take_left]
      have hv : col R A.length = (d,r+1,0) := Blocks.col_right _ ((d,r+1,0)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,r+1,0)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    exact hw.bound _ (by simp; omega) hi'
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,r+1,0)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,r+1,0)::L).length 0 0 j = (d,r+1,0)::L :=
    same_copy A _ _ j
  simp only [hd]

theorem duplicate (A : Mat) (hf : Full (d+1) L x)
    (ht : Tree M b) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (A ++ (d,r+1,0)::L ++ liftBy (d+1) M) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,0)::(L ++ liftBy (d+1) (expand M 1))) := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  rw [← repeat_step (r := r) A (hf.join (.ground (ht.child hm 1).1))]
  conv_lhs => rw [hd]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]


open BMRank (rank)
variable {D E : trio.State}
def Induction (P : Mat) (b : T) (D : trio.State) :=
  ∀ (E : trio.State), rank E < rank D → ∀ {u : T}, Represents P b E.1 u →
    isOT u = true → Tree E.1 u

theorem continuity (h : Hole P b A d F) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = A ++ liftBy d M)
    (hr : Roots D.1 (F x)) (ih : Induction P b D) : Tree D.1 (F x) := by
  obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
  have ho := ht.data.2.2.ot
  have hn : D.1 ≠ [] := by
    rw [hd]; exact List.length_pos_iff.mp (by rw [List.length_append,lift_length];
                                               have := List.length_pos_iff.mpr hm; omega)
  have hl := h.fs_omega hx hc
  have hs : standard (A ++ liftBy d M) := hd ▸ D.2
  have hh (j : Nat) : ∃ (B E : trio.State), E.1 = A ++ liftBy d B.1 ∧
      rank E < rank D ∧ Tree B.1 (fs x (natT j)) ∧ Tree E.1 (fs (F x) (natT j)) := by
    have hf := fs_ot_lt ho ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
    let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
    have hb := ht.path ht.cut.last rfl B.2.1
    have hb' : Tree B.1.1 (fs x (natT j)) := by
      rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb; exact hb
    have hb0 : rank B.1 < rank ht.cut.last := (tree_lt hb' (show Tree ht.cut.last.1 x from ht)).mpr hf.2
    let E : trio.State := ⟨_,down d h.pos A hs hb0.le⟩
    have he : rank E < rank D := by
      rw [Peel.lex,hd]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
    refine ⟨B.1,E,rfl,he,hb',ih E he ?_ ?_⟩
    · rw [(hl j).2]; exact h.fill (.ground hb')
    exact (fs_ot_lt hr.ot ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).1
  apply cofinal_tree hn hr
  · intro i
    obtain ⟨hi,hi'⟩ := ht.child hm i
    obtain ⟨j,hj⟩ := fs_cof_omega _ ho hc _ hi.data.2.2.ot hi'
    obtain ⟨B,E,he,he',hb,ht'⟩ := hh j
    refine ⟨E,?_,he',_,ht',(fs_ot_lt hr.ot ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).2⟩
    rw [Peel.lex,he]
    change TRIO.seqlex (expand D.1 i) _
    rw [hd]
    have hv := Peel.move ht.cut.last hm hz
    have hd' := h.pos
    cases d with
    | zero => omega
    | succ d =>
      rw [(move d A (M := M) hv i).2,Woods.compare]
      exact Peel.lex.mp ((tree_lt (D := trio.step ht.cut.last i) hi hb).mpr hj)
  intro y hy hlt
  obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot (hl 0).1 y hy hlt
  obtain ⟨_,E,_,he,_,ht'⟩ := hh j
  exact ⟨E,he,_,ht',hj⟩

theorem offset (_hn : D.1 ≠ []) (hr : Roots D.1 x) (hc : cof x = .omega)
    (hl : TRIO.seqlex (expand D.1 0) (expand D.1 1))
    (hf : ∀ i, Tree (expand D.1 (i+1)) (fs x (natT i))) : Tree D.1 x := by
  have hv (i : Nat) := fs_ot_lt hr.ot ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  have hh (i : Nat) : Tree (trio.step D i).1 (evaluate (trio.step D i).1) ∧
      evaluate (trio.step D i).1 < x := by
    cases i with
    | zero =>
      have hm : rank (trio.step D 0) < rank (trio.step D 1) := Peel.lex.mpr hl
      have ht := (hf 0).path (trio.step D 1) rfl (BMRank.rank_lt_iff.mp hm).to_reflTransGen
      exact ⟨ht,((tree_lt ht (hf 0)).mp hm).trans (hv 0).2⟩
    | succ i =>
      change Tree (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) ∧ evaluate (expand D.1 (i+1)) < x
      rw [(hf i).eval]; exact ⟨hf i,(hv i).2⟩
  refine .node (fun i => evaluate (trio.step D i).1) D.2.1 D.2.2 hr
    (fun i _ => (hh i).1) (fun i _ => (hh i).2) ?_
  intro t ht hl
  obtain ⟨i,hi⟩ := fs_cof_omega _ hr.ot hc _ ht hl
  exact ⟨i+1,hi.le.trans_eq (hf i).eval.symm⟩

theorem higher_data (ha : Atomic P) (h : Hole P b A d F) (hs : standard (A ++ [(d,r+2,0)])) :
    let N := A ++ [(d,r+2,0)]
    let y := F (Om (idx (r+1)))
    cof y = .omega ∧ TRIO.seqlex (expand N 0) (expand N 1) ∧
    ∀ n, Represents P b (expand N (n+1)) (fs y (natT n)) := by
  let N := A ++ [(d,r+2,0)]
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N A.length = (d,r+2,0) := Blocks.col_right _ [(d,r+2,0)] 0
  obtain ⟨q,hq⟩ := par1_exists hi.e00 hi.r01 (by rw [e1_of_col hc]; omega : 0 < entry N 1 A.length)
  have hh := pred_level hi hq
  rw [e1_of_col hc] at hh
  obtain ⟨B,C,k,G,H,he,hq',hg,hH,hF⟩ := h.factor hi ha List.take_left (e0_of_col hc)
    (anc0_of_par _ _ _ _ hq) (par_lt _ _ _ _ hq) (by omega : entry N 1 q = r+1)
    (by intro j hj hj' _; have := par1_between hq j hj hj'; rw [e1_of_col hc] at this; omega)
  subst F q
  unfold N at hq
  subst A
  dsimp only [Function.comp_apply]
  have ne : H (Om (idx (r+1))) ≠ z := by
    intro hz
    have ht := (hH.diagonal 0).1
    rw [hz] at ht; contradiction
  have hv := hg.fs_omega ne (hH.diagonal 0).1
  refine ⟨(hv 0).1,?_,?_⟩
  · rw [expand_span hH B hq,expand_span hH B hq]
    simp [copies,lift_shift,TRIO.shiftr01]
    exact TRIO.seqlex_prefix hH.head.1 B
  intro n
  rw [expand_span hH B hq,(hv n).2,(hH.diagonal n).2]
  exact hg.fill (hH.iterate _)

theorem higher (ha : Atomic P) (h : Hole P b A d F)
    (hd : D.1 = A ++ [(d,r+2,0)]) (hr : Roots D.1 (F (Om (idx (r+1))))) (ih : Induction P b D) :
    Tree D.1 (F (Om (idx (r+1)))) := by
  have hn : D.1 ≠ [] := by rw [hd]; simp
  obtain ⟨hc,hl,hf⟩ := higher_data ha h (r := r) (hd ▸ D.2)
  rw [← hd] at hl hf
  apply offset hn hr hc hl
  intro n
  exact ih (trio.step D (n+1)) (BMRank.decrease ⟨hn,_,rfl⟩) (hf n)
    (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [hc];exact ⟨n,rfl⟩⟩).1

variable {y : T}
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
      obtain ⟨_,_,_,_,he⟩ := h.fill (Word.single 0 (Word.nil (d+1)))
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
    (hd : D.1 = A ++ (d,r+1,0)::L ++ liftBy (d+1) M)
    (hr : Roots D.1 (F (node r (app y x)))) (ih : Induction P b D) :
    Tree D.1 (F (node r (app y x))) := by
  have hn : D.1 ≠ [] := by rw [hd]; simp
  have hx := Groups.successor ht hm hz
  let u := app y (evaluate (expand M 1))
  rw [hx,← app_assoc] at hr ⊢
  have hc : cof (node r (app u one)) = .omega := cof_succ_arg _ _
  have he := h.fs_omega (by simp [node] : node r (app u one) ≠ z) hc
  apply by_fs D.2 hr (he 0).1
  intro n
  apply ih (trio.step D n) (BMRank.decrease ⟨hn,n,rfl⟩)
  · change Represents P b (expand D.1 n) (fs (F (node r (app u one))) (natT n))
    rw [hd,duplicate (r := r) _ hf ht hm hz,(he n).2,node,fs_succ_arg]
    exact h.fill (Full.copies r (hf.join (.ground (ht.child hm 1).1)) n).word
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
    rcases h' with ⟨r,hd,rfl⟩|⟨M,x,ht,hm,hd,rfl⟩
    · cases r with
      | zero => exact diagonal s.atomic hf hd hr step
      | succ r => exact higher s.atomic hf hd hr step
    by_cases hz : col M (M.length-1) = (0,0,0)
    · cases hf with
      | root hw => exact outer_succ s.atomic hw ht hm hz hd hr step
      | child hp hw => exact inner_succ hp hw ht hm hz hd hr step
    exact continuity hf ht hm hz hd hr step

theorem correct (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (h : Represents P b D.1 y) (ho : isOT y = true) :
    evaluate D.1 = y ∧ BMRank.rank D = BMRank.value y :=
  ⟨(resolve s he h ho).eval,tree_rank (resolve s he h ho)⟩

#print axioms resolve

#print axioms correct
end Ytosk.Inverse.Levels

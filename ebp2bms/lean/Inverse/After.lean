import Inverse.StairPath

/-! # Countable arguments after the initial W_3 inside psi_1 -/
namespace Ytosk.Inverse.After
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Low (Range)
variable {P M : Mat} {x b : T} {n : Nat}

def tailM : Mat := [(2,2,0),(3,3,0)]
def body (M : Mat) := (1,1,0)::(tailM ++ liftBy 2 M)
def put (P M : Mat) := P ++ body M
def term (x : T) := app W3 x
def arg (b x : T) := app b (Low.part (term x))
def val (b x : T) := Low.val b (term x)

theorem tail_full : Levels.Full 2 tailM (node 1 W3) :=
  .snoc (L := []) (r := 1) .nil ((Levels.Word.nil 4).single 2)

theorem word (ht : Tree M x) : Word 2 (tailM ++ liftBy 2 M) (app (node 1 W3) x) :=
  tail_full.join (.ground ht)

theorem atomic (s : Graft.Seed P b) (ht : Tree M x) : Atomic (put P M) :=
  ((word ht).single 0).atomic s.atomic

theorem form (P M : Mat) : put P M = Levels.limit P ++ liftBy 2 M := by
  simp [put,body,Levels.limit,Woods.limit,diag,tailM,List.append_assoc]

theorem empty (P : Mat) : put P [] = Levels.limit P := by simp [form,lift_nil]

theorem raw_ot (hx : isOT x = true) (hl : x ≤ Om one) : isOT (app (node 1 W3) x) = true := by
  apply isOT_app_of inner_ot hx
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (head_le_self _).trans (hl.trans (by decide))

theorem normalize (hx : isOT x = true) (hl : x ≤ Om one)
    (ho : isOT (Low.part (term x)) = true) :
    sf (node 0 (app (node 1 W3) x)) = Low.part (term x) := by
  have ha := raw_ot hx hl
  rw [Levels.node,sf,sf_ot (by decide : isOT (idx 0) = true),sf_ot ha,sf,add_z_right,
    sp_eq_spArg,spArg_app,show spArg (idx 0) z (node 1 W3) = W3 by decide,← sp_eq_spArg]
  exact sp_fold x W3 ho

theorem data (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hw : Word 2 M x) (hx : isOT x = true) (hl : x ≤ Om one)
    (hs : standard (P ++ (1,1,0)::(tailM++M))) (ho : isOT (val b x) = true) :
    Snoc.arg (P ++ (1,1,0)::(tailM++M)) = arg b x ∧
    Roots (P ++ (1,1,0)::(tailM++M)) (val b x) :=
  Levels.outer s he (tail_full.join hw) hs (raw_ot hx hl)
    (normalize hx hl (isOT_app_right (isOT_arg ho))) ho

structure Base (P : Mat) (b : T) : Prop where
  seed : Graft.Seed P b
  eq : Snoc.arg P = b

structure Closed (P N : Mat) (b : T) : Prop extends Base N b where
  range : Low.Range P N

theorem Base.start (s : Base P b) : Closed P P b :=
  ⟨s,.refl _⟩

theorem finish (s : Base P b) (ht : Tree M x) (hv : Tree (put P M) (val b x))
    (hr : Low.Range P (put P M)) : Closed P (put P M) (arg b x) := by
  have ho := hv.data.2.2.ot
  have he : Snoc.arg (put P M) = arg b x :=
    (data s.seed s.eq (.ground ht) ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)).le
      ⟨hv.data.1,hv.data.2.1⟩ ho).1
  refine ⟨⟨⟨atomic s.seed ht,hv,by rw [he]; exact isOT_arg ho,?_⟩,he⟩,hr⟩
  rw [he,arg,summands_app]
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact s.seed.large _ hq
  rw [List.mem_singleton.mp hq]; exact Low.part_le _

theorem move (P : Mat) (h : Third.Moves M) (n : Nat) :
    expand (put P M) n = put P (expand M n) := by
  rw [form,form]; exact (Woods.move 1 _ h n).2

def series (P M : Mat) (n : Nat) := P ++ (List.range n).flatMap (fun _ => body M)

theorem series_succ (P M : Mat) (n : Nat) : series P M (n+1) = put (series P M n) M := by
  simp [series,put,List.range_succ,List.append_assoc]

theorem duplicate (P : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (put P M) n = series P (expand M 1) n := by
  simpa [put,body,series,List.append_assoc] using
    Levels.duplicate (r := 0) (d := 1) P tail_full ht hm hz n

theorem val_lim (b : T) (hn : x ≠ z) (hc : cof x = .omega) (n : Nat) :
    cof (val b x) = .omega ∧ fs (val b x) (natT n) = val b (fs x (natT n)) := by
  have hx : term x ≠ z := fun h => hn (app_eq_z h).2
  have ht : cof (term x) = .omega := by rw [term,cof_app _ hn,hc]
  unfold val
  rw [(Low.limit_fs b hx ht n).2,term,fs_app _ hn]
  exact ⟨(Low.limit_fs b hx ht n).1,rfl⟩

#print axioms data
#print axioms duplicate


theorem complete_step (s : Base P b) (ht : Tree M x) (hv : Tree (put P M) (val b x))
    (hr : ∀ i, Low.Range P (expand (put P M) i)) : Closed P (put P M) (arg b x) := by
  apply finish s ht hv
  have hs : standard (put P M) := ⟨hv.data.1,hv.data.2.1⟩
  apply Low.Range.step hs (atomic s.seed ht).1 _ hr
  refine ⟨?_,?_⟩
  · unfold Certified; rw [hv.eval]; exact hv
  have he : Snoc.arg (put P M) = arg b x :=
    (data s.seed s.eq (.ground ht) ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)).le hs hv.data.2.2.ot).1
  rw [he]; exact isOT_arg hv.data.2.2.ot

open BMRank (rank)
open Woods (tree_lt cofinal_tree down)

theorem close {D : trio.State} (s : Base P b) (ht : Tree M x)
    (hd : D.1 = put P M) (ho : isOT (val b x) = true) : Closed P (put P M) (arg b x) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing P M b x with
  | h D ih =>
    have hs : standard (put P M) := hd ▸ D.2
    have hr : Roots (put P M) (val b x) :=
      (data s.seed s.eq (.ground ht) ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)).le hs ho).2
    have hn : D.1 ≠ [] := by rw [hd]; exact (atomic s.seed ht).1
    by_cases hm : M = []
    · subst M
      have hx : x = z := ht.eval.symm
      subst x
      rw [empty] at hs ⊢
      rw [val,term,app_z_right] at ho
      exact finish s ht (by rw [empty,val,term,app_z_right]; exact limit_tree s.seed s.eq hs ho)
        (by rw [empty]; exact range_limit s.seed s.eq hs ho) |>
          fun h => by rw [empty] at h; exact h
    by_cases hz : col M (M.length-1) = (0,0,0)
    · let y := evaluate (expand M 1)
      have hy := (ht.child hm 1).1
      have hx : term x = app (term y) one := by
        rw [term,Groups.successor ht hm hz,← app_assoc]; rfl
      have hc : cof (val b x) = .omega := by
        rw [val,hx]; exact Low.val_cof _ _ (cof_succ_arg _ _)
      have he (n : Nat) : (trio.step D n).1 = series P (expand M 1) n := by
        change expand D.1 n = _
        rw [hd,duplicate _ ht hm hz]
      have hf (n : Nat) : fs (val b x) (natT n) = psi z (Low.arg b (term y) n) z := by
        rw [val,hx,Low.succ_fs]
      have hh (n : Nat) : Closed P (series P (expand M 1) n) (Low.arg b (term y) n) := by
        induction n with
        | zero => simpa [series,Low.arg,mulT] using s.start
        | succ n rec =>
          have hv := he (n+1)
          have hx' := (fs_ot_lt ho ⟨isOT_natT (n+1),by rw [hc]; exact ⟨_,rfl⟩⟩).1
          rw [hf,Low.arg_succ] at hx'
          rw [series_succ] at hv ⊢
          rw [Low.arg_succ]
          have hi := ih _ (.single ⟨hn,n+1,rfl⟩) rec.toBase hy hv hx'
          exact ⟨hi.toBase,rec.range.trans hi.range⟩
      apply complete_step s ht
      · apply Woods.by_fs hs hr hc
        intro i
        rw [duplicate _ ht hm hz,hf]
        exact (hh i).seed.tree
      intro i
      rw [duplicate _ ht hm hz]
      exact (hh i).range
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl := val_lim b hx hc
    have he' : D.1 = Levels.limit P ++ liftBy 2 M := hd.trans (form _ _)
    have hh (j : Nat) : ∃ B E : trio.State, E.1 = put P B.1 ∧ rank E < rank D ∧
        Tree B.1 (fs x (natT j)) ∧ Tree E.1 (fs (val b x) (natT j)) ∧ Low.Range P E.1 := by
      have hf := fs_ot_lt ht.data.2.2.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
      let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
      have hb := ht.path ht.cut.last rfl B.2.1
      have hb' : Tree B.1.1 (fs x (natT j)) := by
        rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb; exact hb
      have hb0 : rank B.1 < rank ht.cut.last :=
        (tree_lt hb' (show Tree ht.cut.last.1 x from ht)).mpr hf.2
      let E : trio.State := ⟨put P B.1.1,by rw [form]; exact down 2 (by decide) _ (he' ▸ D.2) hb0.le⟩
      have he : rank E < rank D := by
        rw [Peel.lex,he']
        change TRIO.seqlex (put P B.1.1) _
        rw [form]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
      have hv := (fs_ot_lt ho ⟨isOT_natT j,by rw [(hl j).1];exact ⟨j,rfl⟩⟩).1
      rw [(hl j).2] at hv
      have hu := ih E (BMRank.rank_lt_iff.mp he) s hb' rfl hv
      exact ⟨B.1,E,rfl,he,hb',by rw [(hl j).2]; exact hu.seed.tree,hu.range⟩
    have hb (i : Nat) : ∃ E : trio.State, rank (trio.step D i) < rank E ∧ rank E < rank D ∧
        (∃ u, Tree E.1 u ∧ u < val b x) ∧ Low.Range P E.1 := by
      obtain ⟨hi,hi'⟩ := ht.child hm i
      obtain ⟨j,hj⟩ := fs_cof_omega _ ht.data.2.2.ot hc _ hi.data.2.2.ot hi'
      obtain ⟨B,E,he,he'',ht',hv,hR⟩ := hh j
      refine ⟨E,?_,he'',⟨_,hv,(fs_ot_lt ho ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).2⟩,hR⟩
      rw [Peel.lex,he]
      change TRIO.seqlex (expand D.1 i) _
      rw [hd,move _ (M := M) (Peel.move ht.cut.last hm hz),form,form,Woods.compare]
      exact Peel.lex.mp ((tree_lt (D := trio.step ht.cut.last i) hi ht').mpr hj)
    apply complete_step s ht
    · rw [← hd] at hr ⊢
      apply cofinal_tree hn hr
      · intro i
        obtain ⟨E,hi,he,hv,_⟩ := hb i
        exact ⟨E,hi,he,hv⟩
      intro y hy hy'
      obtain ⟨j,hj⟩ := fs_cof_omega _ ho (hl 0).1 _ hy hy'
      obtain ⟨_,E,_,he,_,hv,_⟩ := hh j
      exact ⟨E,he,_,hv,hj⟩
    intro i C hC hp hu
    obtain ⟨E,hi,_,_,hR⟩ := hb i
    apply hR C hC hp
    intro he
    apply hu
    rw [← hd]; exact TRIO.seqlex_trans (Peel.lex.mp hi) he

#print axioms close
end Ytosk.Inverse.After

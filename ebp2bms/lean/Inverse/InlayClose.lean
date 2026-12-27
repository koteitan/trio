import Inverse.InlayStep

/-! # Countable tails under the fixed index-one node -/
namespace Ytosk.Inverse.Inlay.Sub
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open After (Base)
variable {P M : Mat} {x b : T} {n : Nat}

/-- A prefix that admits a further tail at depth two. -/
structure Front where
  tailM : Mat
  stop : T
  floor : Badge.Floor 2 tailM
  reading : ∀ {L : Mat} {x : T}, Deep.Reading 2 L x →
    isOT (Low.part (app stop x)) = true →
    Badge.Reading 1 ((1,1,0)::(tailM++L)) (Low.part (app stop x))
  base : ∀ {P : Mat} {b : T}, Base P b → Inlay.arg ≤ b →
    standard (P ++ (1,1,0)::tailM) → isOT (Low.val b stop) = true →
    After.Closed P (P ++ (1,1,0)::tailM) (app b (Low.part stop))

def initial : Front where
  tailM := inner Canopy.roof.1
  stop := Inlay.stop
  floor := Canopy.piece_floor 2 1 Canopy.roof_tree
  reading := by
    intro L x h ho
    have hp : Canopy.Positive [(Canopy.roof.1,Canopy.ceiling)] := by
      intro p h;rw [List.mem_singleton.mp h];exact ⟨Canopy.roof_tree,by decide⟩
    have hv : Canopy.total [(Canopy.roof.1,Canopy.ceiling)] = stop := by
      rw [Canopy.total_cons,show Canopy.total [] = z from rfl,app_z_right];rfl
    have hh := Canopy.with_row hp (by simp) (by rw [hv];decide) h
      (U:=[]) (by simp [Groups.Sound]) rfl 1
    rw [hv,Canopy.entries_cons,show Canopy.entries 2 1 [] = [] from rfl,
      show Mountain.row 2 1 [] = [] from rfl,List.append_nil,List.append_nil,
      show Mountain.weight [] = z from rfl,show app z x = x from rfl] at hh
    have hr : March.Read 1 1 (inner Canopy.roof.1++L) (app stop x) := ⟨_,hh,Mountain.total (isOT_arg ho)⟩
    have he := hr.cons (March.empty 1) (sf_ot ho) (by rw [app_z_right];exact ho)
    rw [List.append_nil,app_z_right] at he
    exact he.simple
  base := by
    intro P b s hb hs ho
    let D : trio.State := ⟨P ++ fixed,hs⟩
    have hh := solved (D:=D) s hb rfl ho
    have hr := read Canopy.roof_tree (by decide) slot_ot
    have he : Snoc.arg D.1 = app b slot := (hr.roots s.seed s.eq (by decide) hs ho).1
    have hv : Graft.Seed D.1 (app b slot) := by
      refine ⟨hr.shape.atomic s.seed.atomic,hh.1,by rw [he]; exact isOT_arg ho,?_⟩
      rw [he,summands_app]
      intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact s.seed.large _ hq
      rw [List.mem_singleton.mp hq]; exact Low.part_le _
    exact ⟨⟨hv,he⟩,fun E hc hp hu => by
      rcases (Criterion.lex_le (A:=E) (B:=D) hu).eq_or_lt with e|e
      · rw [Common.injective e]
        exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hv.argOT⟩
      obtain ⟨B,h₁,_,_,hv',ho'⟩ := hh.2 E hc.1 hp e
      exact Arbor.range (D:=B) s hv' ho' E hc hp (Criterion.not_lex h₁)⟩

namespace Front
variable (f : Front)
def fixed := (1,1,0)::f.tailM
def body (M : Mat) := (1,1,0)::(f.tailM ++ liftBy 2 M)
def put (P M : Mat) := P ++ f.body M
def term (x : T) := app f.stop x
def arg (b x : T) := app b (Low.part (f.term x))
def val (b x : T) := Low.val b (f.term x)

theorem form (P M : Mat) : f.put P M = (P ++ f.fixed) ++ liftBy 2 M := by
  rw [List.append_assoc];rfl

theorem empty (P : Mat) : f.put P [] = P ++ f.fixed := by simp [form,lift_nil]

theorem atomic (s : Base P b) (ht : Tree M x) (ho : isOT (f.val b x) = true) :
    Atomic (f.put P M) :=
  (f.reading (Deep.ground ht 2) (isOT_app_right (isOT_arg ho))).shape.atomic s.seed.atomic

theorem data (s : Base P b) (ht : Tree M x)
    (hs : standard (f.put P M)) (ho : isOT (f.val b x) = true) :
    Snoc.arg (f.put P M) = f.arg b x ∧ Roots (f.put P M) (f.val b x) :=
  (f.reading (Deep.ground ht 2) (isOT_app_right (isOT_arg ho))).roots s.seed s.eq (by simp) hs ho

theorem finish (s : Base P b) (ht : Tree M x) (hv : Tree (f.put P M) (f.val b x))
    (hr : Low.Range P (f.put P M)) : After.Closed P (f.put P M) (f.arg b x) := by
  have ho := hv.data.2.2.ot
  have he : Snoc.arg (f.put P M) = f.arg b x :=
    (f.data s ht ⟨hv.data.1,hv.data.2.1⟩ ho).1
  refine ⟨⟨⟨f.atomic s ht hv.data.2.2.ot,hv,by rw [he]; exact isOT_arg ho,?_⟩,he⟩,hr⟩
  rw [he,arg,summands_app]
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact s.seed.large _ hq
  rw [List.mem_singleton.mp hq]; exact Low.part_le _

theorem move (P : Mat) (h : Third.Moves M) (n : Nat) :
    expand (f.put P M) n = f.put P (expand M n) := by
  rw [form,form]; exact (Woods.move 1 _ h n).2

def series (P M : Mat) (n : Nat) := P ++ (List.range n).flatMap (fun _ => f.body M)

theorem series_succ (P M : Mat) (n : Nat) : f.series P M (n+1) = f.put (f.series P M n) M := by
  simp [series,put,List.range_succ,List.append_assoc]

theorem duplicate (P : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (f.put P M) n = f.series P (expand M 1) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hw : Badge.Floor 2 (f.tailM ++ liftBy 2 (expand M 1)) :=
    Canopy.floor_app f.floor (Deep.ground (ht.child hm 1).1 2).shape.lower
  rw [series,body,← Badge.repeat_at (d:=1) (r:=0) P hw n]
  conv_lhs => rw [he]
  simp [put,body,lift_shift,TRIO.shiftr01,List.append_assoc]

theorem val_lim (b : T) (hn : x ≠ z) (hc : cof x = .omega) (n : Nat) :
    cof (f.val b x) = .omega ∧ fs (f.val b x) (natT n) = f.val b (fs x (natT n)) := by
  have hx : f.term x ≠ z := fun h => hn (app_eq_z h).2
  have ht : cof (f.term x) = .omega := by rw [term,cof_app _ hn,hc]
  unfold val
  rw [(Low.limit_fs b hx ht n).2,term,fs_app _ hn]
  exact ⟨(Low.limit_fs b hx ht n).1,rfl⟩

#print axioms data
#print axioms duplicate


theorem complete_step (s : Base P b) (ht : Tree M x) (hv : Tree (f.put P M) (f.val b x))
    (hr : ∀ i, Low.Range P (expand (f.put P M) i)) : After.Closed P (f.put P M) (f.arg b x) := by
  apply f.finish s ht hv
  have hs : standard (f.put P M) := ⟨hv.data.1,hv.data.2.1⟩
  apply Low.Range.step hs (f.atomic s ht hv.data.2.2.ot).1 _ hr
  refine ⟨?_,?_⟩
  · unfold Certified; rw [hv.eval]; exact hv
  have he : Snoc.arg (f.put P M) = f.arg b x :=
    (f.data s ht hs hv.data.2.2.ot).1
  rw [he]; exact isOT_arg hv.data.2.2.ot

open BMRank (rank)
open Woods (tree_lt cofinal_tree down)

theorem close {D : trio.State} (s : Base P b) (hmin : Inlay.arg ≤ b) (ht : Tree M x)
    (hd : D.1 = f.put P M) (ho : isOT (f.val b x) = true) : After.Closed P (f.put P M) (f.arg b x) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing P M b x with
  | h D ih =>
    have hs : standard (f.put P M) := hd ▸ D.2
    have hr : Roots (f.put P M) (f.val b x) :=
      (f.data s ht hs ho).2
    have hn : D.1 ≠ [] := by rw [hd]; exact (f.atomic s ht ho).1
    by_cases hm : M = []
    · subst M
      have hx : x = z := ht.eval.symm
      subst x
      rw [empty] at hs ⊢
      rw [val,term,app_z_right] at ho
      rw [arg,term,app_z_right]
      exact f.base s hmin hs ho
    by_cases hz : col M (M.length-1) = (0,0,0)
    · let y := evaluate (expand M 1)
      have hy := (ht.child hm 1).1
      have hx : f.term x = app (f.term y) one := by
        rw [term,Groups.successor ht hm hz,← app_assoc]; rfl
      have hc : cof (f.val b x) = .omega := by
        rw [val,hx]; exact Low.val_cof _ _ (cof_succ_arg _ _)
      have he (n : Nat) : (trio.step D n).1 = f.series P (expand M 1) n := by
        change expand D.1 n = _
        rw [hd,f.duplicate _ ht hm hz]
      have hf (n : Nat) : fs (f.val b x) (natT n) = psi z (Low.arg b (f.term y) n) z := by
        rw [val,hx,Low.succ_fs]
      have hh (n : Nat) : After.Closed P (f.series P (expand M 1) n) (Low.arg b (f.term y) n) := by
        induction n with
        | zero => simpa [series,Low.arg,mulT] using s.start
        | succ n rec =>
          have hv := he (n+1)
          have hx' := (fs_ot_lt ho ⟨isOT_natT (n+1),by rw [hc]; exact ⟨_,rfl⟩⟩).1
          rw [hf,Low.arg_succ] at hx'
          rw [series_succ] at hv ⊢
          rw [Low.arg_succ]
          have hi := ih _ (.single ⟨hn,n+1,rfl⟩) rec.toBase (hmin.trans (le_app_self _ _)) hy hv hx'
          exact ⟨hi.toBase,rec.range.trans hi.range⟩
      apply f.complete_step s ht
      · apply Woods.by_fs hs hr hc
        intro i
        rw [f.duplicate _ ht hm hz,hf]
        exact (hh i).seed.tree
      intro i
      rw [f.duplicate _ ht hm hz]
      exact (hh i).range
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl := f.val_lim b hx hc
    have he' : D.1 = (P ++ f.fixed) ++ liftBy 2 M := hd.trans (f.form _ _)
    have hh (j : Nat) : ∃ B E : trio.State, E.1 = f.put P B.1 ∧ rank E < rank D ∧
        Tree B.1 (fs x (natT j)) ∧ Tree E.1 (fs (f.val b x) (natT j)) ∧ Low.Range P E.1 := by
      have hf := fs_ot_lt ht.data.2.2.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
      let B := ht.cut.descend _ hf.1 ht.cut.last .refl (hf.2.le.trans_eq ht.eval.symm)
      have hb := ht.path ht.cut.last rfl B.2.1
      have hb' : Tree B.1.1 (fs x (natT j)) := by
        rw [val_unique (evaluate_val B.1.2.1 B.1.2.2) B.2.2] at hb; exact hb
      have hb0 : rank B.1 < rank ht.cut.last :=
        (tree_lt hb' (show Tree ht.cut.last.1 x from ht)).mpr hf.2
      let E : trio.State := ⟨f.put P B.1.1,by rw [form]; exact down 2 (by decide) _ (he' ▸ D.2) hb0.le⟩
      have he : rank E < rank D := by
        rw [Peel.lex,he']
        change TRIO.seqlex (f.put P B.1.1) _
        rw [form]; exact (Woods.compare _ _).mpr (Peel.lex.mp hb0)
      have hv := (fs_ot_lt ho ⟨isOT_natT j,by rw [(hl j).1];exact ⟨j,rfl⟩⟩).1
      rw [(hl j).2] at hv
      have hu := ih E (BMRank.rank_lt_iff.mp he) s hmin hb' rfl hv
      exact ⟨B.1,E,rfl,he,hb',by rw [(hl j).2]; exact hu.seed.tree,hu.range⟩
    have hb (i : Nat) : ∃ E : trio.State, rank (trio.step D i) < rank E ∧ rank E < rank D ∧
        (∃ u, Tree E.1 u ∧ u < f.val b x) ∧ Low.Range P E.1 := by
      obtain ⟨hi,hi'⟩ := ht.child hm i
      obtain ⟨j,hj⟩ := fs_cof_omega _ ht.data.2.2.ot hc _ hi.data.2.2.ot hi'
      obtain ⟨B,E,he,he'',ht',hv,hR⟩ := hh j
      refine ⟨E,?_,he'',⟨_,hv,(fs_ot_lt ho ⟨isOT_natT j,by rw [(hl j).1]; exact ⟨j,rfl⟩⟩).2⟩,hR⟩
      rw [Peel.lex,he]
      change TRIO.seqlex (expand D.1 i) _
      rw [hd,f.move _ (M := M) (Peel.move ht.cut.last hm hz),form,form,Woods.compare]
      exact Peel.lex.mp ((tree_lt (D := trio.step ht.cut.last i) hi ht').mpr hj)
    apply f.complete_step s ht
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
end Front
end Ytosk.Inverse.Inlay.Sub


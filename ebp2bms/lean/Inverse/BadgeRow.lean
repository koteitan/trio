import Inverse.Badge
/-! # Forests of ordinary and marked nodes at index one -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}

inductive Row : Nat → Mat → T → Prop
  | nil {d : Nat} : Row d [] z
  | plain {d : Nat} {L R : Mat} {x y : T} : Row d L x → Body (idx 0) (d+1) R y →
      Row d (L ++ block 0 d R) (app x (node 0 y))
  | mark {d : Nat} {L R M : Mat} {x y v : T} : Row d L x → Row (d+1) R y → Tree M v →
      Row d (L ++ marked 0 d (R ++ liftBy (d+1) M)) (app x (node 0 (app Lift.W (app y v))))

theorem Row.append {d L R x y} : Row d L x → Row d R y → Row d (L++R) (app x y) := by
  intro h g
  induction g with
  | nil => simpa
  | plain _ ht ih => rw [← List.append_assoc,← app_assoc];exact (ih h).plain ht
  | mark _ hg ht ih _ => rw [← List.append_assoc,← app_assoc];exact (ih h).mark hg ht

def Line (d : Nat) (N : Mat) (t : T) :=
  ∃ L x M y, Row d L x ∧ Tree M y ∧ N = L ++ liftBy d M ∧ t = app x y

theorem Row.line (h : Row d M x) : Line d M x :=
  ⟨_,_,[],z,h,empty_tree,by simp [lift_nil],by simp⟩

theorem Row.join (h : Row d L x) (g : Line (d+1) M y) :
    Row d (L ++ marked 0 d M) (app x (node 0 (app Lift.W y))) := by
  obtain ⟨_,_,_,_,hg,ht,rfl,rfl⟩ := g
  exact h.mark hg ht

theorem Row.layout (h : Row d L x) : Layout d L := by
  suffices ∀ {M : Mat}, Layout d M → Layout d (L++M) from by
    simpa using this (Badge.layout (Word.nil d))
  induction h with
  | nil => exact fun h => h
  | plain _ g ih =>
    obtain ⟨_,hw⟩ := g.word
    intro M hm
    rw [List.append_assoc,block,List.cons_append]
    exact ih (block_layout 0 (Badge.layout hw).lower hm)
  | mark _ _ ht ih ih' =>
    intro M hm
    rw [List.append_assoc,marked,List.cons_append]
    exact ih (block_layout 0 (fun h => marker_floor (ih' (Badge.layout (.ground ht))) h) hm)

theorem ground (ht : Tree M x) (d : Nat) : Reading d (liftBy d M) x :=
  ⟨layout (.ground ht),ht.data.2.2.ot,(record (.ground ht) ht.data.2.2.ot).read⟩

theorem Row.before (h : Row d L x) (g : Reading d M y) (ho : isOT (app x y) = true) :
    Reading d (L++M) (app x y) := by
  induction h generalizing M y with
  | nil => exact g
  | plain _ hg ih =>
    rw [List.append_assoc,app_assoc]
    rw [app_assoc] at ho
    apply ih _ ho
    obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := hg
    have hh := Before.ground hr.read.1 ht hv
    have he := normalize 0 hv
    rw [spArg_app,hr.read.2] at he
    have ha := isOT_app_right ho
    have hy := sp_fold _ _ (isOT_head ha)
    rw [sp_eq_spArg] at hy
    rw [(psi.inj hy).2.1] at he
    exact Reading.cons hh g he ha
  | mark _ _ ht ih ih' =>
    rw [List.append_assoc,app_assoc]
    rw [app_assoc] at ho
    have ha := isOT_app_right ho
    exact ih (Reading.mark (ih' (ground ht _) (isOT_app_right (isOT_arg ha))) g ha) ho

theorem Line.reading (h : Line d M x) (ho : isOT x = true) : Reading d M x := by
  obtain ⟨_,_,_,_,hf,ht,rfl,rfl⟩ := h
  exact hf.before (ground ht _) ho

def Rep (P : Mat) (b : T) (N : Mat) (t : T) : Prop :=
  ∃ M x, Line 1 M x ∧ N = P ++ M ∧ t = wrap b x

theorem Rep.data (h : Rep P b N t) (s : After.Base P b) (hs : standard N)
    (ho : isOT t = true) : Atomic N ∧ isOT (Snoc.arg N) = true ∧ Roots N t := by
  obtain ⟨M,x,hg,rfl,rfl⟩ := h
  have hr := hg.reading (isOT_app_right (isOT_arg ho))
  refine ⟨hr.shape.atomic s.seed.atomic,?_⟩
  by_cases hm : M = []
  · obtain ⟨_,_,_,_,hf,ht,rfl,rfl⟩ := hg
    obtain ⟨hl,hm⟩ := List.append_eq_nil_iff.mp hm
    have hv := congrArg List.length hm
    rw [Groups.lift_length,List.length_nil] at hv
    have he := ht.eval.symm
    rw [List.length_eq_zero_iff.mp hv] at he
    rw [hl,hm,List.append_nil,List.append_nil,he,show evaluate [] = z from rfl,app_z_right]
    cases hf with
    | nil => simpa [wrap] using And.intro s.seed.argOT s.seed.tree.data.2.2
    | plain => simp [block] at hl
    | mark => simp [marked] at hl
  obtain ⟨hh,hg⟩ := hr.roots s.seed s.eq hm hs ho
  exact ⟨by rw [hh];exact isOT_arg ho,hg⟩

inductive Slot (P : Mat) (b : T) : Mat → Nat → (T → T) → Prop
  | root {L : Mat} {x : T} : Row 1 L x →
      Slot P b (P++L) 1 (wrap (app b x))
  | child {A : Mat} {d : Nat} {F : T → T} {L : Mat} {x : T} :
      Slot P b A d F → Row (d+1) L x →
      Slot P b (A ++ marked 0 d L) (d+1) (fun y => F (node 0 (app (app Lift.W x) y)))

namespace Slot
variable (h : Slot P b A d F)
include h

theorem fill (g : Line d M x) : Rep P b (A ++ M) (F x) := by
  induction h generalizing M x with
  | root hf =>
    obtain ⟨_,_,_,_,hg,ht,rfl,rfl⟩ := g
    exact ⟨_,_,⟨_,_,_,_,hf.append hg,ht,rfl,rfl⟩,by simp,by simp [wrap,app_assoc]⟩
  | child _ hf ih =>
    simp only [List.append_assoc,marked,List.cons_append,app_assoc]
    obtain ⟨_,_,_,v,hg,ht,rfl,rfl⟩ := g
    rw [← List.append_assoc,← app_assoc _ _ v] 
    exact ih (Row.line (Row.mark .nil (hf.append hg) ht))

theorem empty : Rep P b A (F z) := by simpa using h.fill Row.nil.line

theorem plain (hg : Body (idx 0) (d+1) M y) :
    Rep P b (A ++ block 0 d M) (F (node 0 y)) := h.fill (Row.plain .nil hg).line

theorem piece (hg : Piece 0 d M y) : Rep P b (A ++ M) (F (node 0 y)) := by
  obtain ⟨_,_,rfl,hg,_⟩ := hg
  exact h.plain hg.body

theorem arg_ot (ho : isOT (F x) = true) : isOT x = true := by
  induction h generalizing x with
  | root => exact isOT_app_right (isOT_arg ho)
  | child _ _ ih => exact isOT_app_right (isOT_arg (ih ho))

theorem pos : 0 < d := by cases h <;> omega


theorem omega (hc : cof x = .omega) (n : Nat) :
    cof (F x) = .omega ∧ fs (F x) (natT n) = F (fs x (natT n)) := by
  induction h generalizing x with
  | @root L w _ =>
    have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
    have hg : cof (app (app b w) x) = .omega := by rw [cof_app _ hn,hc]
    rw [wrap,(Normal.omega_psi _ hg _).2,fs_app _ hn]
    exact ⟨(Normal.omega_psi _ hg n).1,rfl⟩
  | @child A d F L w _ _ ih =>
    have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
    have hg : cof (app (app Lift.W w) x) = .omega := by rw [cof_app _ hn,hc]
    have hx : cof (node 0 (app (app Lift.W w) x)) = .omega := (Normal.omega_psi _ hg n).1
    refine ⟨(ih hx).1,?_⟩
    dsimp only
    rw [(ih hx).2,node,(Normal.omega_psi (idx 0) hg n).2,fs_app _ hn];rfl

theorem diag (hd : DiagAt a y u x) (v : T) :
    DiagAt a y u (F x) ∧ fsD (F x) v = F (fsD x v) := by
  induction h generalizing x with
  | @root L w _ =>
    have hh := hd.append (app b w) hd.ne_z
    exact ⟨.arg hh.ne_z hh.not_succ hh,by rw [wrap,fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z];rfl⟩
  | @child A d F L w _ _ ih =>
    have hh := hd.append (app Lift.W w) hd.ne_z
    have hx : DiagAt a y u (node 0 (app (app Lift.W w) x)) := .arg hh.ne_z hh.not_succ hh
    refine ⟨(ih hx).1,?_⟩
    dsimp only
    rw [(ih hx).2,node,fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z];rfl

end Slot

#print axioms Slot.fill
#print axioms Rep.data
end Ytosk.Inverse.Badge

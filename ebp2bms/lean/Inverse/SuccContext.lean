import Inverse.SuccRead

/-! # Isolating the last two columns of a successor index -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open TrioSucc (auState sX sR sI sZ towerMatrix)
variable {α : Term} {L : List (Mat × T)}


/-- A path through the summands preceding the copied block. -/
inductive Route : Mat → Nat → Nat → T → Nat → Nat → T → Prop
  | nil {d j : Nat} {a : T} : Route [] d j a d j a
  | plain {P : Mat} {d j i k : Nat} {a b : T} (h : Route P (d+1) (j+1) (add a one) i k b) :
      Route ((d,j,0)::P) d j a i k b
  | unit {P : Mat} {j i k : Nat} {a b : T} {L : List (Mat × T)} (hd : Groups.Placed 0 L) (h : Route P ((j+1)*2) (j+1) (add a (Layers.unit L)) i k b) :
      Route (block j L ++ P) (j*2) j a i k b

theorem Route.rise (h : Route P d j a i k b) (hr : Rise Q i k b s y) :
    Rise (P ++ Q) d j a s y := by
  induction h with
  | nil => exact hr
  | plain _ ih => exact (ih hr).plain
  | unit hd _ ih => rw [List.append_assoc];exact (ih hr).cons hd

/-- Substituting a suffix at the last successor preserves its reading
through all the earlier summands of the subscript. -/
def EndAt (M : Mat) (d j : Nat) (a s : T) (e k : Nat) :=
  ∃ P u, M = P ++ cell e k 0 ∧ s = succ u ∧
    Route P d j a e k u

theorem EndAt.plain (h : EndAt N (d+1) (j+1) (add a one) s i k) :
    EndAt ((d,j,0)::N) d j a s i k := by
  obtain ⟨P,u,hp,he,hr⟩ := h
  exact ⟨(d,j,0)::P,u,by rw [hp];rfl,he,.plain hr⟩

theorem EndAt.cons (h : EndAt N ((j+1)*2) (j+1) (add a (Layers.unit L)) s i k)
    (hd : Groups.Placed 0 L) : EndAt (block j L ++ N) (j*2) j a s i k := by
  obtain ⟨P,u,hp,he,hr⟩ := h
  exact ⟨block j L ++ P,u,by rw [hp,List.append_assoc],he,.unit hd hr⟩

def Final (M : Mat) (d j : Nat) (a s : T) (h : Nat × Nat × Bool × Nat) :=
  EndAt M d j a s (h.2.1-1) (h.2.2.2-2) ∧ 1 ≤ h.2.1 ∧ 2 ≤ h.2.2.2

theorem finite_end (h : AllNil α) (ho : Term.OT α) (ht : TrioStd.AllOne α) :
    ∀ d j r a, isOT a = true →
      Final ((d,j,0)::ofL (addUnits r d true (j+1) (.cons .nil .nil α)))
        d j a (add a (psi z z (readTerm α))) (auState r d true (j+1) (.cons .nil .nil α)) := by
  induction α with
  | nil =>
    intro d j r a ha
    exact ⟨⟨[],a,rfl,add_one_eq_succ ha,.nil⟩,Nat.succ_pos _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  | cons x y t _ _ ih =>
    intro d j r a ha
    obtain ⟨rfl,_,hh⟩ := h
    obtain ⟨rfl,ht⟩ := ht
    have hu := (read_ot _).mpr ho
    obtain ⟨hw,hl⟩ := ih hh ((read_ot _).mp (isOT_psi_iff.mp hu).2.2.1) ht
      (d+1) (j+1) r (add a one) (isOT_add ha rfl)
    have hc := EndAt.plain (a := a) hw
    have he : add (add a one) (psi z z (readTerm t)) =
        add a (psi z z (readTerm (.cons .nil .nil t))) := by
      apply combine
      exact isOT_psi_iff.mpr ⟨rfl,rfl,hu,le_rfl,by simp [comps]⟩
    rw [he] at hc
    exact ⟨hc,hl⟩

theorem final_units (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, isOT a = true → (auState (j*2) r false (j+1) α).2.2.1 = true →
      Final (ofL (addUnits (j*2) r false (j+1) α)) (j*2) j a (add a (readTerm α))
        (auState (j*2) r false (j+1) α) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a ha hs
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hn : b = .nil
    · subst b
      exact finite_end ht hot (hz.1 rfl) (j*2) j (j*2) a ha
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hn

    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    have he' : auState (j*2) r false (j+1) (.cons .nil b t) =
        auState ((j+1)*2) (j*2+1) false (j+2) t := by
      rw [auState,if_neg (mt beq_iff_eq.mp hn),show (j+1)*2 = j*2+2 by omega]
    rw [he'] at hs ⊢
    rw [hm]
    by_cases hnil : t = .nil
    · subst t;contradiction
    obtain ⟨hf,hl⟩ := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) (isOT_add ha (Layers.single hd).1) hs
    have hh := EndAt.cons hf hd
    rw [he,combine hu] at hh
    exact ⟨hh,hl⟩



theorem next_flag : sZ (next X).1 = true := by
  suffices ∀ (α : Term) (d j : Nat) (f : Bool) (i : Nat),
      (auState d j f i (α.addT Term.t1)).2.2.1 = true from this X.1 0 0 false 1
  intro α
  induction α with
  | nil => intro d j f i;cases f <;> rfl
  | cons x b t _ _ ih =>
    intro d j f i
    rw [Term.addT,auState];split
    · split <;> apply ih
    apply ih

def output (X : exbE0.State) (n : Nat) :=
  Extension.output _ (Extension.member_dom (next X) n)

theorem route : ∃ P d r,
    (∀ n, (output X n).1 = P ++ cell d r n) ∧ Route P 0 0 z d r (readTerm X.1) := by
  let Y := next X
  have hn : Y.1 ≠ .nil := fun e => Term.not_lt_nil _ (e ▸ (show X.1 < Y.1 from lt_addT_t1 _))
  have hf : Final (matrix Y) 0 0 z (succ (readTerm X.1)) (auState 0 0 false 1 Y.1) := by
    rw [← at_next X]
    simpa only [add_z_left] using final_units (allNil_of_state Y) Y.2.1 hn 0 0 z rfl (next_flag X)
  obtain ⟨⟨P,u,hp,he,hr⟩,hl,hi⟩ := hf
  have hu := congrArg init he
  rw [init_succ,init_succ] at hu
  subst u
  let d := sX Y.1-1
  let r := sI Y.1-2
  change matrix Y = P ++ cell d r 0 at hp
  change 1 ≤ sX Y.1 at hl
  change 2 ≤ sI Y.1 at hi
  refine ⟨P,d,r,?_,hr⟩
  intro n
  change Extension.translate (member Y n).1 = _
  rw [Extension.on_member,TrioSucc.towerMatrix_pz hn (next_flag X),
    ← show (next Y).1 = Y.1.addT Term.t1 from rfl,← mapped,
    shape_double (next Y) Y rfl hn (next_flag X),hp,List.append_assoc]
  rw [cell,cell,rail_head,rail_head]
  simp only [List.cons_append,show rail _ _ 0 = [] from rfl,List.nil_append]
  rw [show d+1+1 = sX Y.1+1 by unfold d;omega, show r+1 = sI Y.1-1 by unfold r;omega]


theorem description : ∃ P d r,
    (∀ n, (output X n).1 = P ++ cell d r n) ∧
    ∀ Q y, Rise Q d r (readTerm X.1) (succ (readTerm X.1)) y →
      Rise (P ++ Q) 0 0 z (succ (readTerm X.1)) y := by
  obtain ⟨P,d,r,h,hr⟩ := route X
  exact ⟨P,d,r,h,fun _ _ hh => hr.rise hh⟩

theorem positive (a : T) (n j : Nat) : z < gamma a n j := by
  cases j with
  | zero => exact z_lt_psi _ _ _
  | succ j => rw [gamma_next];exact z_lt_psi _ _ _

theorem block_gap (n j : Nat) :
    Gap (succ (readTerm X.1)) (tower (succ (readTerm X.1)) (gamma (readTerm X.1) n j) n) := by
  refine ⟨block_ot X n j,?_⟩
  cases n with
  | zero => exact positive _ _ _
  | succ n => exact z_lt_psi _ _ _

theorem expanded (n j : Nat) :
    Stack.Roots (expand (output X (n+1)).1 (j+2)) (psi z (blockArg (readTerm X.1) n j) z) := by
  obtain ⟨P,d,r,he,hr⟩ := description X
  have hs := Std.exp (j+2) (output X (n+1)).2.1
  rw [he,expand_cell] at hs ⊢
  exact (hr _ _ (rise d r n j _)).roots hs (block_gap X n j)

theorem evaluated (n j : Nat) : evaluate (expand (output X (n+1)).1 (j+2)) =
    psi z (blockArg (readTerm X.1) n j) z :=
  (expanded X n j).value (.exp _ (output _ _).2.1) (expand_ne_SRO (output _ _).2.1 _)

theorem before (n : Nat) :
    evaluate (output X n).1 = psi z (height (readTerm X.1) n) z :=
  (val_unique (evaluate_val (output X n).2.1 (output X n).2.2)
    (Extension.member_hit (next X) n).sound).trans (member_value X n)

theorem local_bounds (n : Nat) : Remaining.At (output X (n+1)).1 := by
  unfold Remaining.At
  rw [before]
  refine ⟨value_ot X _,fun j => ⟨j+2,le_rfl,?_⟩⟩
  rw [evaluated]
  exact bounds X n j

theorem first (n : Nat) : trio.step (output X (n+1)) 1 = output X n := by
  obtain ⟨P,d,r,he,_⟩ := description X
  apply Subtype.ext
  change expand _ _ = _
  rw [he,he,expand_cell,train_next,show train _ _ _ 0 = [] from rfl,List.append_nil]

#print axioms description
#print axioms local_bounds
#print axioms first
end Ytosk.Inverse.Index.SuccTower

import Inverse.RecordSum
import Ytosk.TwoRowU

/-! # Normalized parent and child arguments along the rightmost branch -/
namespace Ytosk.Inverse.Normal
open T Forest Levels
open Groups (liftBy)
open Stack (Tree)
variable {a x y v b w u t : T} {r d : Nat} {L R M : Mat}

def feed (a b : T) (r : Nat) (y : T) := step a b (idx r) y z

/-- b is the effective argument before the child. x is the list of terms read so far. -/
structure Frame (a x b : T) (r : Nat) (y : T) : Prop where
  child : isOT (node r y) = true
  parent : isOT (psi a (feed a b r y) z) = true
  raw : isOT (app x (node r y)) = true
  ordered : isOT (app b (node r y)) = true
  high : b ≠ z → b < y → Om a < node r y → hiP (idx r) y = b ∧ loP (idx r) y ≠ z
  first : b = z → z < y → Om a < node r y → a = idx r →
    hiP (idx r) y = z ∧ loP (idx r) y ≠ z

theorem smaller (h : isOT (app b (node r y)) = true) (ho : isOT (node r v) = true)
    (hl : v < y) : isOT (app b (node r v)) = true := by
  apply isOT_app_of (isOT_app_left h) ho
  intro q hq
  exact (show node r v < node r y from psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)).le.trans
    (summand_ge_of_app h hq)

theorem Frame.replace (h : Frame a x b r y) (hc : isOT (node r v) = true)
    (hl : v < y) (hp : isOT (psi a (feed a b r v) z) = true) : Frame a x b r v := by
  have ht : node r v < node r y := psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)
  refine ⟨hc,hp,smaller h.raw hc hl,smaller h.ordered hc hl,?_,?_⟩
  · intro hn hv hu
    obtain ⟨hh,hlo⟩ := h.high hn (hv.trans hl) (hu.trans ht)
    exact prehi_of_lt hh hlo hv hl
  intro hz hv hu ha
  obtain ⟨hh,hlo⟩ := h.first hz (hv.trans hl) (hu.trans ht) ha
  exact prefc_of_le hh hlo hv hl.le

theorem Frame.drop (h : Frame a x b r y) (ha : isOT a = true)
    (hc : isOT (node r v) = true) (hl : Lhd z v y) (hs : Shape (idx r) y v) :
    Frame a x b r v ∧ Lhd z (feed a b r v) (feed a b r y) ∧
      Shape a (feed a b r y) (feed a b r v) := by
  obtain ⟨hp,hh⟩ := frame_drop ha h.child hc h.parent h.ordered hl hs h.high h.first
    (fun _ => comps_natT (r+1))
  exact ⟨h.replace hc hl.1 hp,hh⟩

theorem Frame.append (h : Frame a x b r y) (hb : b ≠ z ∨ a = idx r ∨ idx r < a) :
    feed a b r y = app b (node r y) := by
  apply step_append h.child h.ordered
  intro hy hu
  by_cases hh : b = z
  · subst b
    rcases hb with h'|h'|h'
    · contradiction
    · exact h.first rfl hy hu h'
    exact (show node r y < Om a from psi_lt_psi_z_iff.mpr (.inl h')).not_ge (le_of_lt hu) |>.elim
  exact h.high hh hy hu

/-- A subtree with a terminal countable forest. All internal nodes have positive finite index. -/
inductive Run : T → Nat → Mat → T → T → Prop
  | nil {a : T} {d : Nat} : Run a d [] z z
  | snoc {a x b w u v : T} {r d : Nat} {L R M : Mat} :
      Run a d L x b → Run (idx r) (d+1) R w u → Tree M v →
      isOT (app w v) = true → Frame a x b r (app u v) →
      Run a d (L ++ (d,r+1,0)::(R ++ liftBy (d+1) M))
        (app x (node r (app u v))) (feed a b r (app u v))

theorem Run.ot (h : Run a d L x b) : isOT x = true := by
  cases h with
  | nil => rfl
  | snoc _ _ _ _ he => exact he.raw

theorem Run.positive (h : Run a d L x b) : ∃ t, Full d L t := by
  induction h with
  | nil => exact ⟨_,.nil⟩
  | @snoc _ _ _ _ _ _ r _ _ _ _ _ _ ht _ _ ih ih' =>
    obtain ⟨_,hl⟩ := ih
    obtain ⟨_,hr⟩ := ih'
    exact ⟨_,hl.snoc (r := r) (hr.join (.ground ht))⟩

theorem Run.read (h : Run a d L x b) : Before d L x ∧ spArg a z x = b := by
  induction h with
  | nil => exact ⟨Before.nil,rfl⟩
  | @snoc a x b w u v r d L R M _ _ ht ho hf ih ih' =>
    refine ⟨Before.snoc ih.1 (Before.ground ih'.1 ht ho) ?_,?_⟩
    · rw [normalize r ho,spArg_app,ih'.2,← show spArg (idx r) u v = app u v from ?_]
      have hh := sp_fold v u hf.child
      rw [sp_eq_spArg] at hh
      exact (psi.inj hh).2.1
    rw [spArg_app,ih.2]; rfl

theorem Run.records (h : Run a d L x b) : Records d L x := Before.end_nil h.read.1 h.ot

#print axioms Frame.drop
#print axioms Run.read
end Ytosk.Inverse.Normal

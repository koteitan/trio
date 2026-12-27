import Inverse.AlternatingCut

/-! # Prefix search as used by ebp2bms.inverse._locate

The cursor keeps the last rejected upper bound, its copy count, and the
number of accepted columns. No monotonicity of the valuation is assumed.
-/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}

structure Cursor where
  top : Mat
  copies : Nat
  size : Nat

def start : Cursor := ⟨SRO,1,0⟩
def live (M : Mat) := col M (M.length-1) ≠ (0,0,0)
instance (M : Mat) : Decidable (live M) := by unfold live;infer_instance

namespace Cursor
variable {c : Cursor}
def stream (c : Cursor) := expand c.top c.copies
def lower (c : Cursor) := c.stream.take c.size
def pivot (c : Cursor) := c.stream.take (c.size+1)
def left (c : Cursor) : Cursor := ⟨c.pivot,2,c.size⟩
def right (c : Cursor) : Cursor :=
  ⟨c.top,if c.size+1 = c.stream.length then c.copies*2 else c.copies,c.size+1⟩

structure Valid (c : Cursor) : Prop where
  std : Std c.top
  live : Locate.live c.top
  pos : 0 < c.copies
  room : c.size < c.stream.length

theorem initial : start.Valid := ⟨.sro,by decide,by decide,by decide⟩

theorem growth (hs : Std M) (hl : live M) :
    StrictMono (fun n => (expand M n).length) := by
  by_cases he : M = SRO
  · subst M;intro i j hij;dsimp;rw [expand_SRO_length,expand_SRO_length];omega
  have hi := (sInvX_std' hs).resolve_left he
  obtain ⟨r,hr⟩ := parLast_of hi.e00 hi.r01 hi.r12 hl
  have hr' := par_lt _ _ _ _ hr
  have hx : r + (M.length-1-r) + 1 = M.length := by omega
  have hz : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
      TRIO.entry M 2 (M.length-1) = 0) := by
    rw [← entry_eq,← entry_eq,← entry_eq]
    unfold live at hl;rw [col_eq_entries] at hl;simpa using hl
  apply strictMono_nat_of_lt_succ
  intro n;dsimp
  rw [expand_eq_gexp _ (n+1) (by omega) hz hr,expand_eq_gexp _ n (by omega) hz hr,
    TRIO.gexp_length hx,TRIO.gexp_length hx,Nat.succ_mul];omega

theorem keep (h : i ≤ j) (hl : k ≤ (expand M i).length) :
    (expand M j).take k = (expand M i).take k := by
  obtain ⟨L,he⟩ := expansion_prefix M h
  rw [he,List.take_append_of_le_length hl]

namespace Valid
variable (h : c.Valid)
include h

theorem pivot_std : standard c.pivot :=
  Sibling.take ⟨.exp _ h.std,expand_ne_SRO h.std _⟩

theorem pivot_len : c.pivot.length = c.size+1 := by
  rw [pivot,List.length_take,min_eq_left h.room]

theorem push : c.pivot = c.lower ++ [col c.stream c.size] :=
  (Sibling.extend (M := c.stream) ⟨.exp _ h.std,expand_ne_SRO h.std _⟩ rfl h.room rfl).1

theorem pivot_gt : TRIO.seqlex c.lower c.pivot := by
  rw [h.push];exact TRIO.seqlex_prefix (by simp) _

theorem pivot_lt (hne : c.top ≠ SRO) : TRIO.seqlex c.pivot c.top := by
  let U : trio.State := ⟨c.top,h.std,hne⟩
  have hn : U.1 ≠ [] := by
    intro e
    have hh := h.live
    change c.top = [] at e
    rw [e] at hh;exact hh rfl
  have ht := Peel.lex.mp (BMRank.decrease (B := U) (A := trio.step U c.copies) ⟨hn,_,rfl⟩)
  change TRIO.seqlex c.stream c.top at ht
  rcases (show c.size+1 ≤ c.stream.length from h.room).eq_or_lt with he|he
  · rw [pivot,he,List.take_length];exact ht
  apply TRIO.seqlex_trans _ ht
  unfold pivot
  conv_rhs => rw [← List.take_append_drop (c.size+1) c.stream]
  exact TRIO.seqlex_prefix (List.length_pos_iff.mp (by simp [he])) _

theorem left (hl : Locate.live c.pivot) : c.left.Valid := by
  have hh : (expand c.pivot 1).length = c.size := by
    rw [expand_one,List.length_take,h.pivot_len];omega
  exact ⟨h.pivot_std.1,hl,show 0 < 2 by decide,hh.symm.trans_lt (growth h.pivot_std.1 hl (by decide : 1 < 2))⟩

theorem left_lower : c.left.lower = c.lower := by
  change (expand c.pivot 2).take c.size = _
  rw [keep (i := 1) (by decide) (by rw [expand_one,List.length_take,h.pivot_len];omega),
    expand_one,h.pivot_len,Nat.add_sub_cancel,pivot,List.take_take,List.take_take]
  simp [lower]

theorem right : c.right.Valid ∧ c.right.lower = c.pivot := by
  have hp := h.pos
  have hr := h.room
  have hh : c.copies ≤ c.right.copies := by unfold Cursor.right;dsimp;split <;> omega
  refine ⟨⟨h.std,h.live,lt_of_lt_of_le hp hh,?_⟩,keep hh h.room⟩
  change c.size+1 < (expand c.top c.right.copies).length
  by_cases he : c.size+1 = c.stream.length
  · rw [he];apply growth h.std h.live; simp only [Cursor.right,if_pos he];omega
  simp only [Cursor.right,if_neg he]
  exact lt_of_le_of_ne hr he

end Valid
end Cursor

abbrev Test := Mat → Ordering
variable {f g : Test} {c : Cursor}

def scan (f : Test) (c : Cursor) : Nat → Option Mat
  | 0 => none
  | n+1 =>
    match f c.pivot with
    | .eq => some c.pivot
    | .gt => if live c.pivot then scan f c.left n else none
    | .lt => scan f c.right n

def locate (f : Test) (n : Nat) : Option Mat :=
  match f [] with
  | .eq => some []
  | .lt => scan f start n
  | .gt => none

inductive Visit (f : Test) : Cursor → Mat → Prop
  | here {c : Cursor} : f c.pivot = .eq → Visit f c c.pivot
  | left {c : Cursor} {N : Mat} : f c.pivot = .gt → live c.pivot → Visit f c.left N → Visit f c N
  | right {c : Cursor} {N : Mat} : f c.pivot = .lt → Visit f c.right N → Visit f c N

def Found (f : Test) (M : Mat) := ∃ k, locate f k = some M

theorem visit_iff : (∃ k, scan f c k = some M) ↔ Visit f c M := by
  constructor
  · rintro ⟨k,h⟩
    induction k generalizing c with
    | zero => contradiction
    | succ k ih =>
      rw [scan] at h
      split at h
      · cases h;exact .here (by assumption)
      · split at h
        · exact .left (by assumption) (by assumption) (ih h)
        contradiction
      exact .right (by assumption) (ih h)
  intro h
  induction h with
  | here he => exact ⟨1,by rw [scan,he]⟩
  | left he hl _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,by simp [scan,he,hl,hk]⟩
  | right he _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,by simp [scan,he,hk]⟩

theorem found_iff : Found f M ↔ (f [] = .eq ∧ M = []) ∨ f [] = .lt ∧ Visit f start M := by
  unfold Found locate
  rw [← visit_iff]
  cases f [] <;> simp [eq_comm]

theorem Visit.spec (h : Visit f c M) (hc : c.Valid) :
    standard M ∧ f M = .eq ∧ TRIO.seqlex c.lower M ∧ (c.top ≠ SRO → TRIO.seqlex M c.top) := by
  induction h with
  | here he => exact ⟨hc.pivot_std,he,hc.pivot_gt,hc.pivot_lt⟩
  | left he hl _ ih =>
    obtain ⟨hs,hf,hg,ht⟩ := ih (hc.left hl)
    rw [hc.left_lower] at hg
    exact ⟨hs,hf,hg,fun hn => TRIO.seqlex_trans (ht hc.pivot_std.2) (hc.pivot_lt hn)⟩
  | right he _ ih =>
    obtain ⟨hs,hf,hg,ht⟩ := ih hc.right.1
    rw [hc.right.2] at hg
    exact ⟨hs,hf,TRIO.seqlex_trans hc.pivot_gt hg,ht⟩

theorem Found.spec (h : Found f M) : standard M ∧ f M = .eq := by
  rcases found_iff.mp h with ⟨he,rfl⟩|⟨_,h⟩
  · exact ⟨⟨by simpa using (std_take Std.sro 0 (Nat.zero_le _)),by decide⟩,he⟩
  exact ⟨(h.spec Cursor.initial).1,(h.spec Cursor.initial).2.1⟩

theorem scan_stable (h : scan f c i = some M) (hl : i ≤ j) : scan f c j = some M := by
  induction i generalizing c j with
  | zero => contradiction
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [scan] at h ⊢
      split at h <;> simp only [*] at *
      · split at h
        · rw [if_pos (by assumption)];exact ih h (by omega)
        contradiction
      exact ih h (by omega)

theorem stable (h : locate f i = some M) (hl : i ≤ j) : locate f j = some M := by
  unfold locate at *
  cases he : f [] <;> rw [he] at h <;> first | exact h | exact scan_stable h hl

theorem Found.unique (h : Found f M) (h' : Found f N) : M = N := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact Option.some.inj ((stable hi (le_max_left i j)).symm.trans (stable hj (le_max_right i j)))

def Separated (f g : Test) : Prop := ∀ Q, f Q = .gt ∨ g Q = .lt

theorem Visit.order (h : Visit f c M) (hc : c.Valid) (hs : Separated f g)
    (h' : Visit g c N) : TRIO.seqlex M N := by
  induction h with
  | @here c he =>
    have hh := (hs c.pivot).resolve_left (by rw [he];simp)
    cases h' with
    | here | left => simp_all
    | right _ hv => rw [← hc.right.2];exact (hv.spec hc.right.1).2.2.1
  | @left c M he hl hv ih =>
    have ht : TRIO.seqlex M c.pivot := (hv.spec (hc.left hl)).2.2.2 hc.pivot_std.2
    cases h' with
    | here => exact ht
    | left _ _ hu => exact ih (hc.left hl) hu
    | right _ hu =>
      have hg := (hu.spec hc.right.1).2.2.1
      rw [hc.right.2] at hg;exact TRIO.seqlex_trans ht hg
  | @right c M he hv ih =>
    have hh := (hs c.pivot).resolve_left (by rw [he];simp)
    cases h' with
    | here | left => simp_all
    | right _ hu => exact ih hc.right.1 hu

theorem Found.order (h : Found f M) (hs : Separated f g) (h' : Found g N) : TRIO.seqlex M N := by
  have hh : g [] = .lt := (hs []).resolve_left (by
    rcases found_iff.mp h with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> simp)
  obtain ⟨_,hv⟩ := (found_iff.mp h').resolve_left (by rw [hh];simp)
  rcases found_iff.mp h with ⟨_,rfl⟩|⟨_,hu⟩
  · exact (hv.spec Cursor.initial).2.2.1
  exact hu.order Cursor.initial hs hv

#print axioms Found.spec
#print axioms Found.unique
#print axioms Found.order
end Ytosk.Inverse.Locate

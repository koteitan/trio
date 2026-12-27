import Inverse.LocateBound

/-! # Deciding standardness by a bounded walk from SRO -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
variable {f : Test} {c : Cursor}

structure Between (c : Cursor) (M : Mat) : Prop where
  before : TRIO.seqlex c.lower M
  after : c.top ≠ SRO → TRIO.seqlex M c.top

theorem Between.start (hn : M ≠ []) : Between Locate.start M := ⟨hn,fun h => (h rfl).elim⟩

theorem Between.upper (h : Between c M) (hc : c.Valid) (hm : standard M) :
    ∃ n, BMRank.rank ⟨M,hm⟩ ≤ BMRank.rank (⟨expand c.top n,.exp n hc.std,expand_ne_SRO hc.std n⟩ : trio.State) := by
  by_cases he : c.top = SRO
  · obtain ⟨n,hn⟩ := Snoc.under hm.1 hm.2
    refine ⟨n,?_⟩
    simp only [he]
    exact BMRank.le hn
  let U : trio.State := ⟨c.top,hc.std,he⟩
  have hl : BMRank.rank ⟨M,hm⟩ < BMRank.rank U := Peel.lex.mpr (h.after he)
  have hn : U.1 ≠ [] := by
    intro hz
    have hh := hc.live
    change c.top = [] at hz
    rw [hz] at hh;exact hh rfl
  rw [BMRank.eqn U hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hg⟩ := hl
  exact ⟨n,Order.lt_succ_iff.mp hg⟩

theorem Between.prefix (h : Between c M) (hc : c.Valid) (hm : standard M) :
    ∃ x Q, M = c.lower ++ x::Q := by
  obtain ⟨n,hn⟩ := h.upper hc hm
  have hle : TRIO.sle M (expand c.top n) := by
    rcases hn.eq_or_lt with h'|h'
    · exact .inl (congrArg Subtype.val (Common.injective h'))
    exact .inr (Peel.lex.mp h')
  obtain ⟨R,hr⟩ := expansion_prefix c.top (le_max_left n c.copies)
  have hu : TRIO.sle M (expand c.top (max n c.copies)) := by
    rw [hr]
    cases R with
    | nil => simpa
    | cons => exact TRIO.sle_trans hle (.inr (TRIO.seqlex_prefix (by simp) _))
  have hx : (expand c.top (max n c.copies)).take c.size = c.lower :=
    Cursor.keep (le_max_right _ _) hc.room.le
  have he := List.take_append_drop c.size (expand c.top (max n c.copies))
  rw [hx] at he
  have hb : ∃ L, M = c.lower ++ L := by
    by_contra! hf
    rw [← he] at hu
    have hh := TRIO.seqlex_of_sle_not_prefix hu hf []
    rw [List.append_nil] at hh
    exact seqlex_irrefl _ (TRIO.seqlex_trans h.before hh)
  obtain ⟨_|⟨x,Q⟩,hh⟩ := hb
  · have := h.before
    rw [hh,List.append_nil] at this
    exact (seqlex_irrefl _ this).elim
  exact ⟨_,_,hh⟩

theorem Between.room (h : Between c M) (hc : c.Valid) (hm : standard M) : c.size < M.length := by
  obtain ⟨_,_,he⟩ := h.prefix hc hm
  rw [he,List.length_append,Cursor.lower,List.length_take,min_eq_left hc.room.le,List.length_cons]
  omega

theorem Between.left (h : Between c M) (hc : c.Valid) (hm : standard M)
    (hx : TRIO.seqlex M c.pivot) : live c.pivot ∧ Between c.left M := by
  refine ⟨?_,⟨by rw [hc.left_lower];exact h.before,fun _ => hx⟩⟩
  obtain ⟨a,Q,ha⟩ := h.prefix hc hm
  rw [ha,hc.push,TRIO.seqlex_append_cancel] at hx
  have hl : TRIO.collt a (col c.stream c.size) :=
    hx.resolve_right (by rintro ⟨_,he⟩;cases Q <;> contradiction)
  unfold live
  have hg : col c.pivot (c.pivot.length-1) = col c.stream c.size := by
    rw [hc.push,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    exact Blocks.col_right _ [_] 0
  rw [hg]
  intro he
  rw [he] at hl
  simp [TRIO.collt] at hl

theorem Between.right (h : Between c M) (hc : c.Valid)
    (hx : TRIO.seqlex c.pivot M) : Between c.right M :=
  ⟨by rw [hc.right.2];exact hx,h.after⟩

def Compares (f : Test) (M : Mat) := ∀ P, standard P →
  (P = M → f P = .eq) ∧ (TRIO.seqlex P M → f P = .lt) ∧ (TRIO.seqlex M P → f P = .gt)

theorem visit {c : Cursor} (hm : standard M) (hf : Compares f M) (hc : c.Valid) (h : Between c M) :
    Visit f c M := by
  obtain ⟨he,hl,hh⟩ := hf _ hc.pivot_std
  rcases TRIO.seqlex_total c.pivot M with heq|hx|hx
  · rw [← heq];exact .here (he heq)
  · have hb := h.right hc hx
    exact .right (hl hx) (visit hm hf hc.right.1 hb)
  obtain ⟨hu,hb⟩ := h.left hc hm hx
  exact .left (hh hx) hu (visit hm hf (hc.left hu) hb)
termination_by c.cost M.length
decreasing_by
  · exact hc.right_cost (hb.room hc.right.1 hm)
  exact hc.left_cost hu (h.room hc hm).le

theorem finds (hm : standard M) (hf : Compares f M) : Found f M := by
  have hs : standard [] := ⟨by simpa using std_take Std.sro 0 (Nat.zero_le _),by decide⟩
  apply found_iff.mpr
  by_cases hn : M = []
  · exact .inl ⟨(hf _ hs).1 hn.symm,hn⟩
  exact .inr ⟨(hf _ hs).2.1 hn,visit hm hf Cursor.initial (.start hn)⟩

def compareMatrix (M : Mat) : Test := fun P =>
  if P = M then .eq else if Search.lex P M then .lt else .gt

theorem compare_correct (M : Mat) : Compares (compareMatrix M) M := by
  intro P _
  unfold compareMatrix
  refine ⟨fun h => if_pos h,fun h => ?_,fun h => ?_⟩
  · rw [if_neg (by rintro rfl;exact seqlex_irrefl _ h),if_pos (Search.lex_iff.mpr h)]
  rw [if_neg (by rintro rfl;exact seqlex_irrefl _ h),
    if_neg (fun hh => seqlex_irrefl _ (TRIO.seqlex_trans h (Search.lex_iff.mp hh)))]

def accepts (M : Mat) : Bool := decide (locate (compareMatrix M) (budget M.length) = some M)

theorem accepts_iff : accepts M = true ↔ Std M ∧ M ≠ SRO := by
  rw [accepts,decide_eq_true_eq,← found_bounded]
  exact ⟨fun h => h.spec.1,fun h => finds h (compare_correct _)⟩

#print axioms visit
#print axioms accepts_iff
end Ytosk.Inverse.Locate

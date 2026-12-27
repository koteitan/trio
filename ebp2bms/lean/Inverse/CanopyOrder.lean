import Inverse.CanopyConvert

/-! # Order and reachability for the interval together with the new sums -/
namespace Ytosk.Inverse.Canopy
open T Forest Relation
open Stack (Tree)
open Groups (liftBy)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT)
variable {x y : T} {L K : List T} {M N : Mat} {a b : exbOT.State} {D E : trio.State}

theorem suffix_lt (hl : TRIO.seqlex M N) (S : Mountain.Cargo) :
    TRIO.seqlex (liftBy 2 M ++ entries 1 0 S) (liftBy 2 N) := by
  rw [Groups.lift_shift,Groups.lift_shift]
  induction M generalizing N with
  | nil =>
    cases N with
    | nil => contradiction
    | cons a N =>
      cases S with
      | nil => exact TRIO.seqlex_nil_iff.mpr (by simp [TRIO.shiftr01])
      | cons p S => exact .inl (Or.inl (show 1 < a.1 + 2 by omega))
  | cons a M ih =>
    cases N with
    | nil => contradiction
    | cons b N =>
      rcases hl with h|⟨rfl,h⟩
      · left
        change TRIO.collt (a.1+2,a.2.1+0,a.2.2) (b.1+2,b.2.1+0,b.2.2)
        unfold TRIO.collt at *
        simp only at *; omega
      exact .inr ⟨rfl,ih h⟩

def Args (L : List T) := ∀ x ∈ L, isOT x = true ∧ x ≠ z ∧ x ≤ Arch.ceiling

theorem order (h : Args L) (g : Args K) (hl : body L < body K) :
    TRIO.seqlex (entries 1 0 (pairs L)) (entries 1 0 (pairs K)) := by
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => exact ((lt_irrefl _) hl).elim
    | cons y K => exact TRIO.seqlex_nil_iff.mpr (by simp [pairs,entries,piece])
  | cons x L ih =>
    cases K with
    | nil => exact (not_lt_z _ hl).elim
    | cons y K =>
      rw [body,body,psi_lt_psi] at hl
      simp only [lt_self_iff_false,true_and, false_or,psi.injEq,psi_lt_psi] at hl
      rw [pairs,pairs,List.map_cons,List.map_cons,entries_cons,entries_cons]
      rcases hl with hl|⟨rfl,hl⟩
      · have hx := h x List.mem_cons_self
        have hy := g y List.mem_cons_self
        have ht := bits_tree hx.1 hx.2.2
        have hu := bits_tree hy.1 hy.2.2
        have he := (Woods.tree_lt (D:=⟨_,ht.data.1,ht.data.2.1⟩)
          (E:=⟨_,hu.data.1,hu.data.2.1⟩) ht hu).mpr hl
        rw [piece_eq,piece_eq,List.append_assoc,List.append_assoc,TRIO.seqlex_append_cancel]
        exact TRIO.seqlex_append_mono (suffix_lt (Peel.lex.mp he) _) _
      rw [TRIO.seqlex_append_cancel]
      exact ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp))
        (fun _ hp => g _ (List.mem_cons_of_mem _ hp)) hl

theorem mono (hx : convert? x = some M) (hy : convert? y = some N) (hl : x < y) :
    TRIO.seqlex M N := by
  obtain ⟨L,h,rfl,rfl⟩ := convert_iff.mp hx
  obtain ⟨K,g,rfl,rfl⟩ := convert_iff.mp hy
  exact .inr ⟨rfl,order h.2.1 g.2.1 ((psi_lt_psi_z_iff.mp hl).resolve_left (lt_irrefl _)).2⟩

theorem seam : convert? Arch.ceiling = some Arch.summit.1 := by
  let t := app one one
  have he : bits t = [(0,0,0),(0,0,0)] := by
    have hs : standard [(0,0,0),(0,0,0)] := Locate.accepts_iff.mp (by decide)
    have hh : Arch.segment.run? (writeTerm t) = some [(0,0,0),(0,0,0)] := by
      apply Arch.run_iff.mpr
      refine ⟨hs.1,hs.2,fun h => ?_,?_⟩
      · exact (show Search.lex Arch.summit.1 [(0,0,0),(0,0,0)] ≠ true by decide) (Search.lex_iff.mpr h)
      rw [read_write,← show evaluate [(0,0,0),(0,0,0)] = t by decide]
      exact evaluate_val hs.1 hs.2
    rw [bits,hh];rfl
  refine convert_iff.mpr ⟨[t],?_,rfl,?_⟩
  · simp [Valid,t]; decide
  rw [output,pairs,List.map_cons,he];rfl

def run? (a : Term) :=
  if readTerm a ≤ Arch.ceiling then Arch.segment.run? a else convert? (readTerm a)

theorem run_sound {a : Term} (h : run? a = some M) : standard M ∧ Val M (readTerm a) := by
  unfold run? at h
  split at h
  · obtain ⟨hs,hn,_,hv⟩ := Arch.run_iff.mp h
    exact ⟨⟨hs,hn⟩,hv⟩
  exact ⟨(sound h).1,(sound h).2.1⟩

theorem extends_old {a : Term} (h : Arch.segment.run? a = some M) : run? a = some M := by
  obtain ⟨⟨A,rfl,ha⟩,hv⟩ := Arch.segment.run_iff.mp h
  have hu := Arch.segment.upper ha
  rw [val_unique (evaluate_val A.2.1 A.2.2) hv] at hu
  exact (if_pos (hu.trans_eq Arch.summit_tree.eval)).trans h

theorem extends_new {a : Term} (h : convert? (readTerm a) = some M) : run? a = some M := by
  rw [run?]
  split
  · rename_i hl
    obtain ⟨hs,hv,_⟩ := sound h
    refine Arch.run_iff.mpr ⟨hs.1,hs.2,?_,hv⟩
    rcases hl.eq_or_lt with he|he
    · rw [he,seam] at h
      rw [← Option.some.inj h]; exact seqlex_irrefl _
    exact fun e => seqlex_irrefl _ (TRIO.seqlex_trans (mono h seam he) e)
  exact h

theorem run_mono {a b : Term} (hx : run? a = some M) (hy : run? b = some N)
    (hl : readTerm a < readTerm b) : TRIO.seqlex M N := by
  unfold run? at hx hy
  by_cases hu : readTerm b ≤ Arch.ceiling
  · have hv := hl.le.trans hu
    rw [if_pos hv] at hx
    rw [if_pos hu] at hy
    obtain ⟨⟨A,rfl,ha⟩,va⟩ := Arch.segment.run_iff.mp hx
    obtain ⟨⟨B,rfl,hb⟩,vb⟩ := Arch.segment.run_iff.mp hy
    rcases TRIO.seqlex_total A.1 B.1 with he|he|he
    · rw [he] at va; exact (hl.ne (val_unique va vb)).elim
    · exact he
    exact (hl.not_gt (Arch.segment.smaller ha (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)) va vb)).elim
  rw [if_neg hu] at hy
  split at hx
  · obtain ⟨_,_,ha,_⟩ := Arch.run_iff.mp hx
    have hh := mono seam hy (lt_of_not_ge hu)
    rcases TRIO.seqlex_total M Arch.summit.1 with he|he|he
    · rwa [he]
    · exact TRIO.seqlex_trans he hh
    contradiction
  exact mono hx hy hl

theorem reach (hx : run? a.1 = some D.1) (hy : run? b.1 = some E.1) :
    TransGen trio.Rel D E ↔ TransGen exbOT.Rel a b := by
  rw [← BMRank.rank_lt_iff,Peel.lex,source_reach]
  refine ⟨fun h => ?_,run_mono hx hy⟩
  rcases lt_trichotomy (readTerm a.1) (readTerm b.1) with hl|he|hl
  · exact hl
  · rw [← read_inj he,hx] at hy
    rw [Option.some.inj hy] at h
    exact (seqlex_irrefl _ h).elim
  exact (seqlex_irrefl _ (TRIO.seqlex_trans h (run_mono hy hx hl))).elim

#print axioms extends_old
#print axioms extends_new
#print axioms reach
end Ytosk.Inverse.Canopy

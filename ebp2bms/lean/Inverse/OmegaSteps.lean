import Inverse.OmegaRead

/-! # Comparing the first omega towers directly with both rewrite systems -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Term (exbOT)
open TrioCofinal
open TrioSucc (towerT)
open Extension (member_eq member_dom on_member output raw EqualRank)
open BMRank (rank)
open Relation

def source (n : Nat) := member omegaIndex (n+1)
def matrixAt (n : Nat) : trio.State := ⟨top n,(top_data n).1⟩

theorem image (n : Nat) : output _ (member_dom omegaIndex (n+1)) = matrixAt n := by
  apply Subtype.ext
  exact (on_member _ _).trans (top_eq n)

theorem tower_step (k i : Nat) : (towerT Term.tw (i+1)).dom = Term.tw ∧
    readTerm ((towerT Term.tw (i+1)).fs (Term.numeral k)) = tower wT (Om (natT k)) i := by
  induction i with
  | zero =>
    have h : Term.fs Term.tw (Term.numeral k) = Term.numeral k := by
      rw [Term.fs_psi_of_one_numeral (b := Term.t1) (by decide)]
      have e : Term.fs Term.t1 .nil = .nil := by rw [Term.fs]; rfl
      rw [e]; rfl
    refine ⟨rfl,?_⟩
    change readTerm (Term.fs (.cons Term.tw .nil .nil) _) = _
    rw [Term.fs_psi_nil_of_lim (by decide) (by decide),h,Term.psi,readTerm,← Witness.read_num]
    rfl
  | succ i ih =>
    rw [towerT,Term.psi,Term.dom_psi_of_tw ih.1,Term.fs_psi_of_tw ih.1,Term.psi,readTerm,ih.2]
    exact ⟨rfl,rfl⟩

theorem step_eq (n k : Nat) :
    readTerm (exbOT.step (source n) k).1 = fs (evaluate (top n)) (natT k) := by
  have h := tower_step k (n+1)
  change readTerm (Term.fs (member omegaIndex (n+1)).1 (Term.idx (member omegaIndex (n+1)).1 k)) = _
  rw [member_eq,show omegaIndex.1 = Term.tw from rfl,Term.psi,Term.idx,Term.dom_psi_of_tw h.1,
    if_neg (by decide),Term.fs_psi_of_tw h.1,Term.psi,readTerm,h.2,value,(limit_seq n k).2]
  rfl

theorem match_step (n k : Nat) :
    Val (ofL ((bmsAllL 2).step (raw _ (member_dom omegaIndex (n+1))) k).1)
      (readTerm (exbOT.step (source n) (k+1)).1) := by
  rw [Extension.raw,image,embed,← expand_bridge (matrixAt n).2.1,step_eq,← eval_step]
  change Val (ofL (toL _)) _
  rw [ofL_toL]
  exact evaluate_val (trio.step (matrixAt n) (k+1)).2.1 (trio.step (matrixAt n) (k+1)).2.2

theorem strict (n : Nat) : StrictMono (fun k => readTerm (exbOT.step (source n) k).1) := by
  intro i j hij
  simp only [step_eq,value]
  exact Nested.increasing (limit_seq _ 0).1 hij

theorem no_match (n k : Nat) :
    ¬Val (ofL ((bmsAllL 2).step (raw _ (member_dom omegaIndex (n+1))) k).1)
      (readTerm (exbOT.step (source n) k).1) :=
  fun h => (strict n (Nat.lt_succ_self k)).ne (val_unique h (match_step n k))

#print axioms match_step
#print axioms no_match

theorem rank_at (n : Nat)
    (h : ∀ i, ∃ k > i, BMRank.Correct (trio.step (matrixAt n) (k+1))) :
    EqualRank _ (member_dom omegaIndex (n+1)) := by
  have hh (i : Nat) : ∃ k > i, rank (trio.step (matrixAt n) (k+1)) =
      IsWellFounded.rank exbOT.Rel (exbOT.step (source n) (k+1)) := by
    obtain ⟨k,hk,_,he⟩ := h i
    refine ⟨k,hk,?_⟩
    rw [he,Term.rank_exbOT_eq_val]
    change BMRank.value (evaluate (expand (top n) (k+1))) = _
    rw [eval_step,← step_eq,BMRank.value,write_read]
  have hn : (matrixAt n).1 ≠ [] := by intro he;cases he
  have hr (k : Nat) : rank (trio.step (matrixAt n) k) < rank (matrixAt n) :=
    BMRank.decrease ⟨hn,k,rfl⟩
  rw [EqualRank,Extension.raw,image,embed,← bm4_rank]
  change rank (matrixAt n) = Rewrite.rank Term.exbOT_wf (source n)
  rw [Rewrite.rank_def]
  apply le_antisymm
  · rw [BMRank.eqn _ hn]
    refine Ordinal.iSup_le ?_
    intro i
    obtain ⟨k,hk,he⟩ := hh i
    have hu := BMRank.le (expansion_reach (matrixAt n) (by omega : i ≤ k+1))
    rw [he] at hu
    refine Order.succ_le_of_lt (hu.trans_lt (IsWellFounded.rank_lt_of_rel ?_))
    refine ⟨?_,k+1,rfl⟩
    change (source n).1 ≠ .nil
    rw [source,member_eq];intro h;cases h
  rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le ?_
  rintro ⟨_,_,i,rfl⟩
  obtain ⟨k,hk,he⟩ := hh i
  have hl := rank_lt_of_transGen ((source_reach _ _).mpr (strict n (by omega : i < k+1)))
  rw [← he] at hl
  exact Order.succ_le_of_lt (hl.trans (hr _))

theorem successor_rank
    (h : ∀ i, ∃ n > i, ∀ j, ∃ k > j, BMRank.Correct (trio.step (matrixAt n) (k+1))) :
    Googology.Goals.TrioRankAt (next omegaIndex) := by
  apply tower_rank _ omegaIndex rfl
  intro i
  obtain ⟨n,hn,hh⟩ := h i
  have he := rank_at n hh
  rw [EqualRank,Extension.raw_member] at he
  exact ⟨n+1,by omega,he⟩

#print axioms rank_at
#print axioms successor_rank
end Ytosk.Inverse.Index.OmegaTower

import Inverse.WidthClosure
import Inverse.IndexOrder

/-! # The part of a three-row matrix restricted to pure powers of omega -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}

/-- Mark the lower endpoint of a pair of consecutive row-2 ones on a
parent path and every descendant of a marked column. Every edge leaving a
marked column must end in row-1 zero. -/
structure Marks (M : Mat) (F : Nat → Prop) : Prop where
  rule : ∀ {i j}, j < M.length → par M 0 j = some i →
    (entry M 2 i = 1 → entry M 2 j = 1 → F j) ∧
    (F i → F j ∧ entry M 1 j = 0)

def Pure (M : Mat) := ∃ F, Marks M F

theorem Marks.take (h : Marks M F) (n : Nat) : Marks (M.take n) F := by
  constructor
  intro i j hj hp
  rw [List.length_take] at hj
  have hi := par_lt _ _ _ _ hp
  rw [par_take M 0 j (by omega)] at hp
  simp only [entry_take M _ (show i < n by omega),entry_take M _ (show j < n by omega)]
  exact h.rule (by omega) hp

section
variable (hl : r + L + 1 = M.length) (hL : 0 < L) (ha : Anc0 M r (r+L))
  (hn : 1 ≤ n)
local notation "N" => TRIO.gexp M r L d e n

include hl hL in
theorem row_two (hi : i < (N).length) : entry N 2 i = entry M 2 (phi0 r L i) := by
  rw [TRIO.gexp_length hl] at hi
  rcases lt_or_ge i r with h|h
  · rw [phi0_lt h,eN_low hl 2 h]
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp hL h hi
  rw [phi0_copy hq,e2N_blk hl hk hq]

include hl hL ha hn in
theorem copied (h : Marks M F) (hy : d = 0 ∧ e = 0 ∨
    entry M 0 (r+L) = entry M 0 r + d ∧ entry M 2 r = 0 ∧ 0 < entry M 1 (r+L)) :
    Marks N (F ∘ phi0 r L) := by
  have hb : ∀ q, q < L → Anc0 M r (r+q) :=
    fun q hq => anc_between ha _ (by omega) (by omega)
  constructor
  intro i j hj hp
  have hi := par_lt _ _ _ _ hp
  simp only [Function.comp_apply,row_two hl hL hj,row_two hl hL (hi.trans hj)]
  rcases lt_or_ge j (r+L) with h'|h'
  · rw [phi0_lt_x h',phi0_lt_x (hi.trans h'),entry_gexp_pre hl hn _ h']
    rw [par0N_low hl hn h'] at hp
    exact h.rule (by omega) hp
  rw [TRIO.gexp_length hl] at hj
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp hL (show r ≤ j by omega) hj
  have hk' : 1 ≤ k := by by_contra! he;rw [show k = 0 by omega,zero_mul] at h';omega
  rw [phi0_copy hq,e1N_blk hl hk hq]
  rcases Nat.eq_zero_or_pos q with rfl|hq'
  · simp only [Nat.add_zero] at hp ⊢
    rcases hy with ⟨rfl,rfl⟩|⟨he,h2,h1⟩
    · rw [par0N_root0 hl hL hb rfl hk] at hp
      have hi' := par_lt _ _ _ _ hp
      rw [phi0_lt hi']
      simpa using h.rule (by omega) hp
    · obtain ⟨u,hu⟩ := par0_of_anc ha (by omega)
      have hru := anc0_par ha (by omega) hu
      rw [par0N_root hl hk' hk hru hu he] at hp
      cases hp
      have hpu : phi0 r L (u + (k-1)*L) = u := by
        have := hru.le; have := par_lt _ _ _ _ hu
        rw [show u + (k-1)*L = r + ((k-1)*L + (u-r)) by omega,phi0_copy (by omega)]
        omega
      rw [hpu]
      refine ⟨by intros;omega,fun hf => ?_⟩
      have := (h.rule (by omega) hu).2 hf
      omega
  · obtain ⟨u,hu⟩ := par0_of_anc (hb _ hq) (by omega)
    have hru := (par_ge_root (hb _ hq) hq' hu).le
    have hul := par_lt _ _ _ _ hu
    rw [par0N_blk hl hb hk hq' hq hu] at hp
    cases hp
    rw [show u+k*L = r+(k*L+(u-r)) by omega,phi0_copy (by omega),Nat.add_sub_of_le hru]
    obtain ⟨ht,hf⟩ := h.rule (by omega) hu
    refine ⟨ht,fun h' => ⟨(hf h').1,?_⟩⟩
    have hz := (hf h').2
    split
    · rename_i hg
      have := (le1_window (by omega) (hb q hq)).mp hg _ (hb q hq) (.refl _) (by omega)
      omega
    · omega

end


theorem Pure.expand (h : Pure M) (hs : SInvX M) (n : Nat) : Pure (Ytosk.expand M n) := by
  obtain ⟨F,h⟩ := h
  by_cases he : M.length < 2
  · rw [expand_short he]; exact ⟨F,by simpa using h.take 0⟩
  rcases expand_cases M n (by omega) with he|⟨r,hp,he⟩
  · rw [he]; exact ⟨F,h.take _⟩
  rw [he]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [gexp_n0];exact ⟨F,h.take _⟩
  have hl := par_lt _ _ _ _ hp
  have hq : r + (M.length-1-r) = M.length-1 := by omega
  have ha := anc0_of_par _ _ _ _ hp
  refine ⟨_,copied (by omega) (by omega) (by rw [hq];exact ha) hn h ?_⟩
  rw [hq]
  by_cases hz : TRIO.srow M (M.length-1) = 0
  · left;simp [hz]
  have h1 : par M 1 (M.length-1) = some r := by
    have ht : TRIO.srow M (M.length-1) ≤ 2 := by unfold TRIO.srow;split_ifs <;> omega
    rcases show TRIO.srow M (M.length-1) = 1 ∨ TRIO.srow M (M.length-1) = 2 by omega with h'|h' <;>
      rw [h'] at hp
    · exact hp
    exact par1_of_par2 hs.z2 hs.toSInv.z1c (by omega) hp
  have he0 : entry M 0 r < entry M 0 (M.length-1) := anc0_e0_lt ha hl.ne
  right
  refine ⟨?_,e2_r_zero h1 ha hl.ne hs.z2 hs.toSInv.z1c,Nat.zero_lt_of_lt (par1_entry_lt h1)⟩
  rw [if_pos (by omega)]
  exact (Nat.add_sub_of_le he0.le).symm

open BMRank (rank)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State}

theorem Pure.down (h : Pure A.1) (hr : ReflTransGen trio.Rel B A) : Pure B.1 := by
  induction hr with
  | refl => exact h
  | @tail D E _ hr ih =>
    obtain ⟨_,n,rfl⟩ := hr
    exact ih (h.expand (sInvXJ_std E.2.1 E.2.2).1 n)

def top : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,1),(3,0,0),(4,1,0)],
  Locate.accepts_iff.mp (by decide)⟩

theorem step_row (hn : 3 ≤ j) (hj : j < (expand top.1 n).length) :
    entry (expand top.1 n) 1 j = 0 := by
  have he : expand top.1 n = TRIO.gexp top.1 3 1 1 0 n :=
    expand_eq_gexp top.1 n (by decide) (by decide) (r := 3) (by decide)
  rw [he,TRIO.gexp_length (by rfl : 3+1+1 = top.1.length)] at hj
  rw [he]
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp (Lb := 1) (by decide) hn hj
  rw [e1N_blk (by rfl : 3+1+1 = top.1.length) hk hq,show q = 0 by omega]
  split <;> simp <;> rfl

theorem step_pure (n : Nat) : Pure (expand top.1 n) := by
  refine ⟨fun i => 2 ≤ i,⟨?_⟩⟩
  intro i j hj hp
  have hi := par_lt _ _ _ _ hp
  constructor
  · intro he _
    by_contra! hh
    have ho := (sInv_expand (sInvXJ_std top.2.1 top.2.2).1 n)
    have := ho.r12 0 (ho.r01 0 ho.e00)
    rw [show i = 0 by omega] at he
    omega
  · intro h
    exact ⟨by omega,step_row (by omega) hj⟩

theorem below (h : rank A < rank top) : Pure A.1 := by
  cases BMRank.rank_lt_iff.mp h with
  | single hr =>
    obtain ⟨_,n,rfl⟩ := hr
    exact step_pure n
  | tail he hr =>
    obtain ⟨_,n,rfl⟩ := hr
    exact Pure.down (step_pure n) he.to_reflTransGen

theorem original (X : exbE0.State) : rank (state X) < rank top := by
  apply Extension.raw_reach.mp
  rw [embed_eq]
  exact (trio_transGen_iff _ _ TrioCofPsi.trioStdL_topE0
    (TrioCofPsi.trioStdL_omegaIndexMatrix X)).mpr (under X)

theorem top_bad : ¬ Pure top.1 := by
  rintro ⟨F,h⟩
  have h2 := (h.rule (i := 1) (j := 2) (by decide) (by decide)).1 (by decide) (by decide)
  have h3 := ((h.rule (i := 2) (j := 3) (by decide) (by decide)).2 h2).1
  have h4 := ((h.rule (i := 3) (j := 4) (by decide) (by decide)).2 h3).2
  exact absurd h4 (by decide)

theorem pure_iff : Pure A.1 ↔ rank A < rank top := by
  refine ⟨fun h => ?_,below⟩
  by_contra! he
  apply top_bad
  rcases he.eq_or_lt with he|he
  · rwa [Common.injective he]
  exact h.down (BMRank.rank_lt_iff.mp he).to_reflTransGen

theorem lex_iff : Pure A.1 ↔ TRIO.seqlex A.1 top.1 := pure_iff.trans Peel.lex

theorem all_original (X : exbE0.State) (hr : ReflTransGen trio.Rel B (state X)) :
    Pure B.1 := (below (original X)).down hr

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.pure_iff
#print axioms Ytosk.Inverse.Index.Shield.all_original

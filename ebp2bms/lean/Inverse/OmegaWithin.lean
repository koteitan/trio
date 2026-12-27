import Inverse.IndexLocalize
import Inverse.OmegaHit
import Ytosk.V3ExpT2D

/-! # Active columns below the first infinite successor index -/
namespace Ytosk.Inverse.Index.Strip
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}

/-- Mark a row-2 one and its descendants along edges of constant row 1.
A positive label bounds the remaining length on these paths. -/
structure Track (M : Mat) (m : Nat) (f : Nat → Nat) : Prop where
  le : ∀ i, f i ≤ m
  start : ∀ {i}, i < M.length → entry M 2 i = 1 → 0 < f i
  rule : ∀ {i j}, j < M.length → par M 0 j = some i → 0 < f i →
    (f i = 1 → entry M 1 j = 0) ∧ (entry M 1 i ≤ entry M 1 j →
    entry M 1 i = entry M 1 j ∧ entry M 2 j = 0 ∧ 0 < f j ∧ f j < f i)

theorem Track.edge (h : Track M m f) (hj : j < M.length) (hp : par M 0 j = some i)
    (hf : 0 < f i) : entry M 1 i ≤ entry M 1 j →
    entry M 1 i = entry M 1 j ∧ entry M 2 j = 0 ∧ 0 < f j ∧ f j < f i := (h.rule hj hp hf).2

def Fits (M : Mat) (m : Nat) := ∃ f, Track M m f
def Safe (M : Mat) := ∃ m, Fits M m

theorem Track.take (h : Track M m f) (n : Nat) : Track (M.take n) m f := by
  refine ⟨h.le,?_,?_⟩
  · intro i hi
    rw [List.length_take] at hi
    rw [entry_take M _ (show i < n by omega)]
    exact h.start (by omega)
  intro i j hj hp
  rw [List.length_take] at hj
  have hi := par_lt _ _ _ _ hp
  rw [par_take M 0 j (by omega)] at hp
  simp only [entry_take M _ (show i < n by omega),entry_take M _ (show j < n by omega)]
  exact h.rule (by omega) hp

theorem Track.cold (h : Track M m f) (hj : j < M.length) (hp : par M 1 j = some i) :
    f i = 0 := by
  have hi := par_lt _ _ _ _ hp
  obtain ⟨u,hu,ha⟩ := anc0_child (anc0_of_par M _ _ _ hp) hi.ne
  have := par1_between hp u ha (par_lt _ _ _ _ hu)
  have := par1_entry_lt hp
  by_contra! hn
  have := (h.edge (ha.le.trans_lt hj) hu (by omega) (by omega)).1
  omega

theorem Track.no_bump (h : Track M m f) (hs : SInv M) (hj : j ∈ children M i) :
    col M j ≠ bump M i := by
  intro he
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have hi := h.start ((par_lt _ _ _ _ hp).trans hl) (hs.bumpE2 _ _ hj he)
  have := (h.edge hl hp hi (bump_e1 he).symm.le).2.1
  have : entry M 2 j = 1 := (bump_eq he).2.2
  omega

theorem Track.direct (h : Track M m f) (hs : SInv M) (hJ : RowJ M)
    (hj : j < M.length) (hp : par M 2 j = some i) : par M 0 j = some i := by
  have h1 := par1_of_par2 hs.z2 hs.z1c hj hp
  have ha := anc0_of_par M _ _ _ hp
  have hn := (par_lt _ _ _ _ hp).ne
  obtain ⟨u,hu⟩ := par0_of_anc ha hn
  rcases (anc0_par ha hn hu).le.eq_or_lt with rfl|hi
  · exact hu
  obtain ⟨_,_,_,he,_⟩ := (par2_iff M hj).mp hp
  have he' : entry M 2 i < entry M 2 j := he
  have := hs.z2 j
  have := hJ j u (by omega) hu
  have := par1_between h1 u (anc0_of_par M _ _ _ hu) hi
  exfalso
  apply h.no_bump hs (mem_children_iff.mpr ⟨hj,hu⟩)
  rw [col_eq_entries]; unfold bump
  rw [hs.r0p _ _ hu,show entry M 2 j = 1 by omega,show entry M 1 j = entry M 1 u by omega]

section
variable (hl : r + L + 1 = M.length) (hL : 0 < L) (ha : Anc0 M r (r+L))
  (hn : 1 ≤ n)
local notation "N" => TRIO.gexp M r L d e n

include hl hL ha hn in
theorem copied (h : Track (M.take (r+L)) m f) (hy : d = 0 ∧ e = 0 ∨
    entry M 0 (r+L) = entry M 0 r + d ∧ par M 1 (r+L) = some r ∧
    f r = 0 ∧ (e = 0 ∨ par M 0 (r+L) = some r) ∧
    (∀ u, par M 0 (r+L) = some u → f u = 1 → entry M 1 r = 0)) :
    Track N m (f ∘ phi0 r L) := by
  have edge : ∀ {i j}, j < r+L → par M 0 j = some i → 0 < f i →
      (f i = 1 → entry M 1 j = 0) ∧ (entry M 1 i ≤ entry M 1 j →
      entry M 1 i = entry M 1 j ∧ entry M 2 j = 0 ∧ 0 < f j ∧ f j < f i) := by
    intro i j hj hp
    have hi := par_lt _ _ _ _ hp
    have he := h.rule (j := j) (i := i) (by rw [List.length_take];omega)
      (by rw [par_take _ _ _ hj,hp])
    rwa [entry_take _ _ (hi.trans hj),entry_take _ _ hj,entry_take _ _ hj] at he
  have hb : ∀ q, q < L → Anc0 M r (r+q) :=
    fun q hq => anc_between ha _ (by omega) (by omega)
  refine ⟨fun i => h.le _,?_,?_⟩
  · intro i hi
    rw [Shield.row_two hl hL hi]
    have hh : phi0 r L i < r+L := by
      unfold phi0
      have := Nat.mod_lt (i-r) hL
      split <;> omega
    rw [← entry_take _ _ hh]
    apply h.start
    rw [List.length_take];omega
  intro i j hj hp
  have hi := par_lt _ _ _ _ hp
  simp only [Function.comp_apply,Shield.row_two hl hL hj]
  rcases lt_or_ge j (r+L) with h'|h'
  · rw [phi0_lt_x h',phi0_lt_x (hi.trans h'),entry_gexp_pre hl hn _ h',
      entry_gexp_pre hl hn _ (hi.trans h')]
    rw [par0N_low hl hn h'] at hp
    exact edge (by omega) hp
  rw [TRIO.gexp_length hl] at hj
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp hL (show r ≤ j by omega) hj
  have hk' : 1 ≤ k := by by_contra! he;rw [show k = 0 by omega,zero_mul] at h';omega
  rw [phi0_copy hq,e1N_blk hl hk hq]
  rcases Nat.eq_zero_or_pos q with rfl|hq'
  · simp only [Nat.add_zero] at hp ⊢
    rcases hy with ⟨rfl,rfl⟩|⟨he,h1,hc,h0,ht⟩
    · rw [par0N_root0 hl hL hb rfl hk] at hp
      have hi' := par_lt _ _ _ _ hp
      rw [phi0_lt hi',eN_low hl 1 hi']
      simpa using edge (by omega) hp
    · obtain ⟨u,hu⟩ := par0_of_anc ha (by omega)
      have hru := anc0_par ha (by omega) hu
      rw [par0N_root hl hk' hk hru hu he] at hp
      cases hp
      have := hru.le
      have := par_lt _ _ _ _ hu
      rw [show u + (k-1)*L = r + ((k-1)*L + (u-r)) by omega,phi0_copy (by omega),
        e1N_blk hl (by omega) (by omega),Nat.add_sub_of_le hru.le]
      intro hf
      have hne : r ≠ u := by intro hh;rw [hh] at hc;omega
      have hz := h0.resolve_right (by rw [hu];simp [Ne.symm hne])
      have := par1_between h1 u (anc0_of_par M _ _ _ hu) (by omega)
      have := par1_entry_lt h1
      have := ht _ hu
      simp [hz];omega
  · obtain ⟨u,hu⟩ := par0_of_anc (hb _ hq) (by omega)
    have hru := par_ge_root (hb _ hq) hq' hu
    have hul := par_lt _ _ _ _ hu
    have := hru.le
    rw [par0N_blk hl hb hk hq' hq hu] at hp
    cases hp
    rw [show u+k*L = r+(k*L+(u-r)) by omega,phi0_copy (by omega),
      e1N_blk hl hk (by omega),Nat.add_sub_of_le hru.le]
    intro hf
    obtain ⟨ht,hedge⟩ := edge (by omega) hu hf
    constructor
    · intro htip
      have ht' := ht htip
      split
      · rename_i hg
        have := (le1_window (by omega) (hb q hq)).mp hg _ (hb q hq) (.refl _) (by omega)
        omega
      · omega
    intro hg
    have hc := guard_par hru hu (by omega)
    have hle : entry M 1 u ≤ entry M 1 (r+q) := by split_ifs at hg <;> grind
    have hh := hedge hle
    refine ⟨?_,hh.2⟩
    have he := hh.1
    have hd : e ≠ 0 → u ≠ r := by
      intro hne rfl
      have := (hy.resolve_left (by simp [hne])).2.2.1
      omega
    by_cases hz : e = 0
    · simp [hz,he]
    have := (guard_eq hru hu (by omega) · (hd hz) hle)
    split_ifs <;> grind

end

theorem Track.expandAt (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hp : par M (TRIO.srow M (M.length-1)) (M.length-1) = some r) (hn : 1 ≤ n) :
    Track (TRIO.gexp M r (M.length-1-r)
        (if 0 < TRIO.srow M (M.length-1) then entry M 0 (M.length-1) - entry M 0 r else 0)
        (if 1 < TRIO.srow M (M.length-1) then entry M 1 (M.length-1) - entry M 1 r else 0)
        n) m (f ∘ phi0 r (M.length-1-r)) := by
  have hl := par_lt _ _ _ _ hp
  have hq : r + (M.length-1-r) = M.length-1 := by omega
  have ha := anc0_of_par _ _ _ _ hp
  refine copied (by omega) (by omega) (by rw [hq];exact ha) hn (h.take _) ?_
  rw [hq]
  by_cases hz : TRIO.srow M (M.length-1) = 0
  · left;simp [hz]
  have ht : TRIO.srow M (M.length-1) ≤ 2 := by unfold TRIO.srow;split_ifs <;> omega
  have h1 : par M 1 (M.length-1) = some r := by
    rcases show TRIO.srow M (M.length-1) = 1 ∨ TRIO.srow M (M.length-1) = 2 by omega with h'|h' <;>
      rw [h'] at hp
    · exact hp
    exact par1_of_par2 hs.z2 hs.toSInv.z1c (by omega) hp
  have he0 : entry M 0 r < entry M 0 (M.length-1) := anc0_e0_lt ha hl.ne
  right
  refine ⟨?_,h1,h.cold (by omega) h1,?_,?_⟩
  · rw [if_pos (by omega)]
    exact (Nat.add_sub_of_le he0.le).symm
  · split
    · right
      rw [show TRIO.srow M (M.length-1) = 2 by omega] at hp
      exact h.direct hs.toSInv hJ (by omega) hp
    · exact .inl rfl
  intro u hu hf
  have := (h.rule (by omega) hu (by omega)).1 hf
  have := par1_entry_lt h1
  omega

theorem Fits.expand (h : Fits M m) (hs : SInvX M) (hJ : RowJ M) (n : Nat) :
    Fits (Ytosk.expand M n) m := by
  obtain ⟨f,h⟩ := h
  by_cases he : M.length < 2
  · rw [expand_short he]; exact ⟨f,by simpa using h.take 0⟩
  rcases expand_cases M n (by omega) with he|⟨r,hp,he⟩
  · rw [he]; exact ⟨f,h.take _⟩
  rw [he]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [gexp_n0];exact ⟨f,h.take _⟩
  exact ⟨_,h.expandAt hs hJ hp hn⟩

theorem Fits.down (h : Fits A.1 m) (hr : ReflTransGen trio.Rel B A) : Fits B.1 m := by
  induction hr with
  | refl => exact h
  | @tail D E _ hr ih =>
    obtain ⟨_,n,rfl⟩ := hr
    obtain ⟨hs,hj⟩ := sInvXJ_std E.2.1 E.2.2
    exact ih (h.expand hs hj n)

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.Fits.down

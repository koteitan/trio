import Inverse.IndexSubscripts

/-! # A bound on the number of marked edges in any parent chain -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {f : Nat → Nat} {m : Nat}

structure Labels (M : Mat) (m : Nat) (F : Nat → Prop) (f : Nat → Nat) extends Marks M F where
  le : ∀ i, f i ≤ m
  down : ∀ {i j}, j < M.length → par M 0 j = some i → F i → f j < f i

def Layer (M : Mat) (m : Nat) := ∃ F f, Labels M m F f

theorem Labels.take (h : Labels M m F f) (n : Nat) : Labels (M.take n) m F f := by
  refine ⟨h.toMarks.take n,h.le,?_⟩
  intro i j hj hp
  rw [List.length_take] at hj
  rw [par_take M 0 j (by omega)] at hp
  exact h.down (by omega) hp

section
variable (hl : r + L + 1 = M.length) (hL : 0 < L) (ha : Anc0 M r (r+L))
  (hn : 1 ≤ n)
local notation "N" => TRIO.gexp M r L d e n

include hl hL ha hn in
theorem Labels.copied (h : Labels M m F f) (hy : d = 0 ∧ e = 0 ∨
    entry M 0 (r+L) = entry M 0 r + d ∧ entry M 2 r = 0 ∧ 0 < entry M 1 (r+L)) :
    Labels N m (F ∘ phi0 r L) (f ∘ phi0 r L) := by
  have hb : ∀ q, q < L → Anc0 M r (r+q) :=
    fun q hq => anc_between ha _ (by omega) (by omega)
  refine ⟨Shield.copied hl hL ha hn h.toMarks hy,fun i => h.le _,?_⟩
  intro i j hj hp
  have hi := par_lt _ _ _ _ hp
  simp only [Function.comp_apply]
  rcases lt_or_ge j (r+L) with h'|h'
  · rw [phi0_lt_x h',phi0_lt_x (hi.trans h')]
    rw [par0N_low hl hn h'] at hp
    exact h.down (by omega) hp
  rw [TRIO.gexp_length hl] at hj
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp hL (show r ≤ j by omega) hj
  have hk' : 1 ≤ k := by by_contra! he;rw [show k = 0 by omega,zero_mul] at h';omega
  rw [phi0_copy hq]
  rcases Nat.eq_zero_or_pos q with rfl|hq'
  · simp only [Nat.add_zero] at hp ⊢
    rcases hy with ⟨rfl,rfl⟩|⟨he,h2,h1⟩
    · rw [par0N_root0 hl hL hb rfl hk] at hp
      have hi' := par_lt _ _ _ _ hp
      rw [phi0_lt hi']
      exact h.down (by omega) hp
    · obtain ⟨u,hu⟩ := par0_of_anc ha (by omega)
      have hru := anc0_par ha (by omega) hu
      rw [par0N_root hl hk' hk hru hu he] at hp
      cases hp
      have hpu : phi0 r L (u + (k-1)*L) = u := by
        have := hru.le; have := par_lt _ _ _ _ hu
        rw [show u + (k-1)*L = r + ((k-1)*L + (u-r)) by omega,phi0_copy (by omega)]
        omega
      rw [hpu]
      intro hf
      have := (h.rule (by omega) hu).2 hf
      omega
  · obtain ⟨u,hu⟩ := par0_of_anc (hb _ hq) (by omega)
    have hru := (par_ge_root (hb _ hq) hq' hu).le
    have hul := par_lt _ _ _ _ hu
    rw [par0N_blk hl hb hk hq' hq hu] at hp
    cases hp
    rw [show u+k*L = r+(k*L+(u-r)) by omega,phi0_copy (by omega),Nat.add_sub_of_le hru]
    exact h.down (by omega) hu

end

theorem Layer.expand (h : Layer M m) (hs : SInvX M) (n : Nat) : Layer (Ytosk.expand M n) m := by
  obtain ⟨F,f,h⟩ := h
  by_cases he : M.length < 2
  · rw [expand_short he]; exact ⟨F,f,by simpa using h.take 0⟩
  rcases expand_cases M n (by omega) with he|⟨r,hp,he⟩
  · rw [he]; exact ⟨F,f,h.take _⟩
  rw [he]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [gexp_n0];exact ⟨F,f,h.take _⟩
  have hl := par_lt _ _ _ _ hp
  have hq : r + (M.length-1-r) = M.length-1 := by omega
  have ha := anc0_of_par _ _ _ _ hp
  refine ⟨_,_,Labels.copied (by omega) (by omega) (by rw [hq];exact ha) hn h ?_⟩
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

theorem Layer.down (h : Layer A.1 m) (hr : ReflTransGen trio.Rel B A) : Layer B.1 m := by
  induction hr with
  | refl => exact h
  | @tail D E _ hr ih =>
    obtain ⟨_,n,rfl⟩ := hr
    exact ih (h.expand (sInvXJ_std E.2.1 E.2.2).1 n)


def line (n : Nat) := trio.step top (n+1)

theorem line_eq (n : Nat) : (line n).1 = TRIO.gexp top.1 3 1 1 0 (n+1) :=
  expand_eq_gexp top.1 (n+1) (by decide) (by decide) (r := 3) (by decide)

theorem line_len (n : Nat) : (line n).1.length = n+4 := by
  rw [line_eq,TRIO.gexp_length (by rfl : 3+1+1 = top.1.length)];omega

theorem line_front (h : i < 3) : col (line n).1 i = col top.1 i := by
  rw [line_eq,colN_low (by rfl : 3+1+1 = top.1.length) h]

theorem line_at (h : 3 ≤ i) (hi : i < n+4) : col (line n).1 i = (i,0,0) := by
  rw [line_eq,col_eq_entries,show i = 3+((i-3)*1+0) by omega]
  have hk : i-3 < n+1 := by omega
  have hl : 3+1+1 = top.1.length := rfl
  rw [e0N_blk hl hk (by decide),e1N_blk hl hk (by decide),e2N_blk hl hk (by decide)]
  rw [show entry top.1 0 (3+0) = 3 from rfl,show entry top.1 1 (3+0) = 0 from rfl,
    show entry top.1 2 (3+0) = 0 from rfl]
  simp

theorem line_depth (h : i < n+4) : entry (line n).1 0 i = i := by
  by_cases hi : i < 3
  · change (col _ _).1 = _
    rw [line_front hi]
    interval_cases i <;> rfl
  exact e0_of_col (line_at (by omega) h)

theorem chain (h : i+1 < n+4) : par (line n).1 0 (i+1) = some i := by
  rw [par0_spec,line_depth h,line_depth (show i < n+4 by omega)]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem line_bad : ¬ Layer (line n).1 n := by
  rintro ⟨F,f,h⟩
  have h2 := (h.rule (i := 1) (j := 2) (by rw [line_len];omega) (chain (by omega))).1
    (e2_of_col ((line_front (by decide : 1 < 3)).trans (by rfl : col top.1 1 = (1,1,1))))
    (e2_of_col ((line_front (by decide : 2 < 3)).trans (by rfl : col top.1 2 = (2,1,1))))
  have ht : ∀ j, 2 ≤ j → j < n+4 → F j ∧ f j + j ≤ n + 2 := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => ⟨h2,Nat.add_le_add_right (h.le _) _⟩
    | succ j hj ih =>
      intro hl
      obtain ⟨hfj,hj'⟩ := ih (by omega)
      have hv : j+1 < (line n).1.length := by rw [line_len];omega
      have := h.down hv (chain hl) hfj
      exact ⟨((h.rule hv (chain hl)).2 hfj).1,by omega⟩
  have := ht (n+3) (by omega) (by omega)
  omega

theorem line_step (n k : Nat) : expand (line n).1 k = TRIO.gexp (line n).1 (n+2) 1 0 0 k := by
  have hx : (line n).1.length - 1 = n+3 := by rw [line_len];omega
  have he := line_at (n := n) (i := n+3) (by omega) (by omega)
  have ht : TRIO.srow (line n).1 ((line n).1.length - 1) = 0 := by
    rw [hx]
    change (if 0 < entry (line n).1 2 (n+3) then 2 else if 0 < entry (line n).1 1 (n+3) then 1 else 0) = 0
    rw [e2_of_col he,e1_of_col he];decide
  rw [expand_eq_gexp_t0 _ _ (by rw [line_len];omega) _ (r := n+2) _ ht,hx,
    show n+3-(n+2) = 1 by omega]
  · rw [hx]
    exact fun hz => absurd ((e0_of_col he).symm.trans hz.1) (by omega)
  · rw [ht,hx]
    exact chain (by omega)


theorem last_edge (hj : j < (expand (line n).1 k).length)
    (hp : par (expand (line n).1 k) 0 j = some i) :
    i < n+2 ∧ (2 ≤ i → entry (expand (line n).1 k) 1 j = 0) := by
  have hl : n+2+1+1 = (line n).1.length := by rw [line_len]
  have hi := par_lt _ _ _ _ hp
  rcases lt_or_ge j (n+2) with h|h
  · refine ⟨by omega,fun hi' => ?_⟩
    rw [line_step] at hj ⊢
    rw [TRIO.gexp_length (j0 := n+2) (Lb := 1) hl] at hj
    rw [eN_low (r := n+2) (L := 1) hl _ h]
    exact e1_of_col (line_at (by omega) (by omega))
  rw [line_step] at hj hp ⊢
  rw [TRIO.gexp_length (j0 := n+2) (Lb := 1) hl] at hj
  obtain ⟨c,q,hc,hq,rfl⟩ := TRIO.gexp_pos_decomp (Lb := 1) (by decide) h hj
  have he : q = 0 := by omega
  subst q
  rw [e1N_blk (r := n+2) (L := 1) hl hc (by decide)]
  rw [Nat.add_zero (c*1),par0N_root0 (r := n+2) (L := 1) hl (by decide) (by
    intro q hq; rw [show q = 0 by omega,Nat.add_zero];exact .refl _) rfl hc,
    chain (i := n+1) (n := n) (by omega)] at hp
  cases hp
  refine ⟨by omega,fun hi' => ?_⟩
  have he := e1_of_col (line_at (i := n+2) (n := n) (by omega) (by omega))
  simp [he]

theorem direct (n k : Nat) : Layer (expand (line n).1 k) n := by
  refine ⟨fun i => 2 ≤ i,fun i => min n (n+2-i),⟨⟨?_⟩,fun _ => min_le_left _ _,?_⟩⟩
  · intro i j hj hp
    obtain ⟨_,hg⟩ := last_edge hj hp
    refine ⟨fun h2 _ => ?_,fun hi => ⟨by have := par_lt _ _ _ _ hp;omega,hg hi⟩⟩
    have ha := sInv_expand (sInvXJ_std (line n).2.1 (line n).2.2).1 k
    have := ha.r12 0 (ha.r01 0 ha.e00)
    have := par_lt _ _ _ _ hp
    by_contra! hs
    rw [show i = 0 by omega] at h2
    omega
  · intro i j hj hp hi
    have := (last_edge hj hp).1
    have := par_lt _ _ _ _ hp
    omega

theorem layer_iff : Layer A.1 n ↔ rank A < rank (line n) := by
  constructor
  · intro h
    by_contra! he
    apply line_bad (n := n)
    rcases he.eq_or_lt with he|he
    · rwa [Common.injective he]
    exact h.down (BMRank.rank_lt_iff.mp he).to_reflTransGen
  intro h
  cases BMRank.rank_lt_iff.mp h with
  | single hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact direct n k
  | tail he hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact Layer.down (direct n k) he.to_reflTransGen

def towerIndex (n : Nat) : exbE0.State := ⟨twr (n+3),OT_twr _,small (allNil_twr _)⟩

theorem original_line (n : Nat) : line n = state (towerIndex n) := by
  apply Subtype.ext
  apply toL_injective
  have hh : toL (line n).1 = expandRL 3 n TrioStd.topE0 :=
    congrArg Subtype.val (expand_bridge top.2.1 n)
  change _ = toL (ofL (omegaIndexMatrix (twr (n+3))))
  rw [hh,TrioStd.expandRL_topE0,TrioStd.omegaIndexMatrix_twr]
  simp [ofL,toL,colL,List.map_map,Function.comp_def,List.getD_eq_getElem?_getD]

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.layer_iff
#print axioms Ytosk.Inverse.Index.Shield.original_line

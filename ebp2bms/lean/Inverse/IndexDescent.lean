import Inverse.LinkPeel

/-! # All BM4 steps on the extended domain -/
namespace Ytosk.Inverse.Index.Extension
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}

structure Regular (D : trio.State) : Prop where
  localStep : Remaining.Local D
  standard : ∀ i, isOT (evaluate (expand D.1 i)) = true
  monotone : Monotone (fun i => evaluate (expand D.1 i))
  bounds : D.1 ≠ [] → Remaining.At D.1

theorem of_hits (h : Domain a) (hh : ∀ E, trio.Rel E (output _ h) → ∃ b, Hit b E) :
    Regular (output _ h) := by
  have hd := search h
  have he := OmegaTower.hit_eval hd
  have hot : isOT (evaluate (output _ h).1) = true := by rw [he];exact (read_ot _).mpr a.2.1
  have step (i : Nat) : ∃ b, Hit b (trio.step (output _ h) i) := by
    by_cases hn : (output _ h).1 = []
    · have ht : trio.step (output _ h) i = output _ h := by
        apply Subtype.ext
        change expand _ i = _
        rw [hn];rfl
      rw [ht];exact ⟨a,hd⟩
    exact hh _ ⟨hn,i,rfl⟩
  refine ⟨⟨hot,?_⟩,?_,?_,domain_bounds h⟩
  · intro E hr
    obtain ⟨b,hb⟩ := hh E hr
    rw [OmegaTower.hit_eval hb,he]
    exact (source_reach _ _).mp ((hb.reach hd).mp (.single hr))
  · intro i
    obtain ⟨b,hb⟩ := step i
    change isOT (evaluate (trio.step _ _).1) = true
    rw [OmegaTower.hit_eval hb]
    exact (read_ot _).mpr b.2.1
  intro i j hij
  obtain ⟨b,hb⟩ := step i
  obtain ⟨c,hc⟩ := step j
  change evaluate (trio.step _ _).1 ≤ evaluate (trio.step _ _).1
  rw [OmegaTower.hit_eval hb,OmegaTower.hit_eval hc]
  exact hb.le hc (expansion_reach _ hij)

theorem linked (h : LinkCell.Linked X.1) (n : Nat) : Regular (Band.state X n) := by
  have ht := h.aligned n
  have he := OmegaTower.hit_eval (show Hit _ (Band.state X n) from member_hit X (n+1))
  have hp (k : Nat) : evaluate (expand (Band.state X n).1 (k+1)) < evaluate (Band.state X n).1 := by
    rw [he,h.value]
    exact (source_reach _ _).mp (.single ⟨LinkCell.Aligned.ne,k+1,rfl⟩)
  refine ⟨⟨ht.bounds.1,?_⟩,?_,?_,fun _ => ht.bounds⟩
  · rintro _ ⟨_,k,rfl⟩
    cases k with
    | zero => exact (h.zero_lt n 0).trans (hp 0)
    | succ k => exact hp k
  · rintro (_|k)
    · obtain ⟨b,hb⟩ := h.zero_hit n
      exact (congrArg isOT (OmegaTower.hit_eval hb)).trans ((read_ot _).mpr b.2.1)
    rw [h.value];exact (read_ot _).mpr (exbOT.step _ _).2.1
  intro i j hij
  cases j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij;exact le_rfl
  | succ j =>
    cases i with
    | zero => exact (h.zero_lt n j).le
    | succ i =>
      simp only [h.value]
      exact ht.inc.monotone hij

theorem regular (h : Domain a) : Regular (output _ h) := by
  have hh := h
  rcases hh with ⟨n,rfl⟩|⟨Y,n,rfl⟩
  · exact of_hits h (closed_below _ (Term.le_iff_lt_or_eq.mpr (.inl (num_member _ _ _)))).output
  cases n with
  | zero => rw [out_zero];exact of_hits _ (source_closed Y).output
  | succ n =>
    by_cases hn : Y.1 = .nil
    · exact of_hits h (closed_below _ (Term.le_iff_lt_or_eq.mpr (.inl
        (term_cross Y omegaIndex (by rw [hn];decide) _ _)))).output
    rcases Term.dom_eq_one_or_tw _ Y.2.1 (Term.lt_trans Y.2.2 te0_lt_tW) hn with hd|hd
    · obtain ⟨Z,he,_⟩ := previous Y hd
      obtain rfl : Y = next Z := Subtype.ext he
      apply of_hits
      rintro _ ⟨_,j,rfl⟩
      exact SuccTower.step_hit Z n j
    rcases Band.split_limit hd with hl|hi
    · exact linked hl n
    exact of_hits h (hi.closed n).output

theorem cofinal_values (h : Domain a) (hn : (output _ h).1 ≠ []) {b : T} (hy : isOT b = true) (hl : b < readTerm a.1)
    (k : Nat) : ∃ n ≥ k, b ≤ evaluate (expand (output _ h).1 n) := by
  have ha := (regular h).bounds hn
  unfold Remaining.At at ha
  rw [OmegaTower.hit_eval (search h)] at ha
  have hz : readTerm a.1 ≠ z := fun e => not_lt_z b (e ▸ hl)
  have hp : ∃ i, b ≤ fs (readTerm a.1) (natT i) := by
    rcases cof_of_lt_Om1 _ ha.1 (val_lt_Om1 (search h).sound) hz with hc|hc
    · exact ⟨0,le_fs_of_cof_succ hc hl _⟩
    obtain ⟨i,hh⟩ := fs_cof_omega _ ha.1 hc b hy hl
    exact ⟨i,hh.le⟩
  obtain ⟨i,hi⟩ := hp
  obtain ⟨n,_,hh,_⟩ := ha.2 i
  exact ⟨max k n,le_max_left _ _,hi.trans (hh.trans ((regular h).monotone (le_max_right _ _)))⟩


def target (h : Domain a) (i : Nat) := ofL ((bmsAllL 2).step (raw _ h) i).1

theorem target_eq (h : Domain a) (i : Nat) :
    target h i = expand (output _ h).1 (i+1) := by
  rw [target,raw,embed,← expand_bridge (output _ h).2.1]
  exact ofL_toL _

theorem downward (h : Domain a) (hn : (output _ h).1 ≠ []) (i : Nat) :
    isOT (evaluate (target h i)) = true ∧ evaluate (target h i) < readTerm a.1 := by
  rw [target_eq,← OmegaTower.hit_eval (search h)]
  exact ⟨(regular h).standard _,(regular h).localStep.2 _ ⟨hn,i+1,rfl⟩⟩

theorem present (h : Domain a) (hn : (output _ h).1 ≠ []) : a.1 ≠ .nil := by
  intro he
  have ht := (downward h hn 0).2
  rw [he] at ht
  exact not_lt_z _ ht

theorem interleave (h : Domain a) (hn : (output _ h).1 ≠ []) :
    (∀ i k, ∃ j ≥ k, readTerm (exbOT.step a i).1 ≤ evaluate (target h j)) ∧
    (∀ j, ∃ i, evaluate (target h j) ≤ readTerm (exbOT.step a i).1) := by
  have ha := present h hn
  constructor
  · intro i k
    have hr : exbOT.Rel (exbOT.step a i) a := ⟨ha,i,rfl⟩
    obtain ⟨j,hj,hl⟩ := cofinal_values h hn ((read_ot _).mpr (exbOT.step a i).2.1)
      ((source_reach _ _).mp (.single hr)) (k+1)
    exact ⟨j-1,by omega,by rw [target_eq,Nat.sub_add_cancel (by omega : 1 ≤ j)];exact hl⟩
  intro j
  obtain ⟨ho,hl⟩ := downward h hn j
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a ha
    ((read_ot (writeTerm (evaluate (target h j)))).mp (by rwa [read_write]))
    ((read_lt _ _).mp (by rwa [read_write]))
  exact ⟨i,by simpa only [read_write] using (read_le _ _).mpr hi⟩

#print axioms regular
#print axioms downward
#print axioms interleave
end Ytosk.Inverse.Index.Extension

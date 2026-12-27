import Inverse.LowStep

/-! # The entire (110) construction below its first fixed point -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft
open Stack (Tree Roots)
open Principal (standard)
variable {P M : Mat} {x y b : T} {i n : Nat}

def Below (b x : T) := ∀ y, y ≤ x → y < val b y

theorem Below.of_le (h : x ≤ psi z b z) : Below b x :=
  fun y hy => (hy.trans h).trans_lt (by
    have hh := wrap_lt b (show z < part y from z_lt_psi _ _ _)
    simpa [wrap,val] using hh)

theorem Below.mono (h : Below b x) (hy : y ≤ x) : Below b y :=
  fun _ he => h _ (he.trans hy)

theorem Large.mono (h : Large P x) (hy : y ≤ x) : Large P y := by
  rcases hy.eq_or_lt with rfl|hh
  · exact h
  exact fun _ he => (part_lt hh).le.trans (h _ he)

theorem after (s : Graft.Seed P b) (h : Large P x) (ht : Tree M x) (hv : Tree (put P M) (val b x)) :
    Graft.Seed (put P M) (app b (part x)) ∧ Large (put P M) x := by
  have he := raw s h ht hv.data.1 hv.data.2.1
  have hl : Large (put P M) x := by
    unfold Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part x from List.mem_singleton.mp hq]
  have ho := part_ot ht.data.2.2.ot (val_lt_Om1 (Tower.val ht))
  exact ⟨⟨atomic s.atomic,hv,by rw [he]; exact isOT_app_of s.argOT ho h,
    fun q hq => (part_le x).trans (hl q hq)⟩,hl⟩

theorem iterate (ht : Tree M x)
    (ih : ∀ {Q : Mat} {c : T}, Graft.Seed Q c → Large Q x → Below c x →
      standard (put Q M) → Tree (put Q M) (val c x))
    (s : Graft.Seed P b) (h : Large P x) (hb : Below b x)
    (hs : ∀ n, standard (series P M n)) (n : Nat) :
    Graft.Seed (series P M n) (arg b x n) ∧ Large (series P M n) x ∧ Below (arg b x n) x := by
  induction n with
  | zero =>
    simp [series,arg,mulT,app_z_right]
    exact ⟨s,h,hb⟩
  | succ n ind =>
    have hx := hs (n+1)
    rw [series_succ] at hx
    rw [series_succ,arg_succ]
    have hh := after ind.1 ind.2.1 ht (ih ind.1 ind.2.1 ind.2.2 hx)
    exact ⟨hh.1,hh.2,Below.of_le (ind.2.2 x le_rfl).le⟩

theorem build (ht : Tree M x)
    (s : Graft.Seed P b) (h : Large P x) (hb : Below b x)
    (hs : standard (put P M)) : Tree (put P M) (val b x) := by
  induction ht generalizing P b with
  | @node M x f std ne hr kids lt co ih =>
    have ht : Tree M x := .node f std ne hr kids lt co
    have hv := roots s h ht (hb _ le_rfl) hs.1 hs.2
    have he (n : Nat) : standard (expand (put P M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    by_cases hn : M = []
    · subst M
      rw [← ht.eval]
      rw [show put P [] = diag P by simp [form,block,diag,TRIO.shiftr01]] at hs ⊢
      exact (advance s hs.1 hs.2).tree
    by_cases hz : col M (M.length-1) = (0,0,0)
    · have hx : x = app (f 1) one := by rw [Groups.successor ht hn hz,(kids 1 hn).eval]
      have hi := iterate (kids 1 hn) (fun {Q c} => ih 1 hn (P := Q) (b := c))
        s (h.mono (lt 1 hn).le) (hb.mono (lt 1 hn).le)
        (fun n => by rw [← duplicate _ hn hz]; exact he _)
      have hc : Ytosk.cof (val b x) = .omega := by rw [hx]; exact val_cof _ _ (cof_succ_arg _ _)
      refine .node (fun n => psi z (arg b (f 1) n) z) hs.1 hs.2 hv ?_ ?_ ?_
      · intro n _
        rw [duplicate _ hn hz]; exact (hi n).1.tree
      · intro n _
        have hh := (fs_ot_lt hv.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
        rw [hx,succ_fs] at hh
        rwa [hx]
      intro y hy hl
      obtain ⟨n,hh⟩ := fs_cof_omega _ hv.ot hc _ hy hl
      rw [hx,succ_fs] at hh
      exact ⟨n,hh.le⟩
    have hm := Peel.move (⟨M,std,ne⟩ : trio.State) hn hz
    refine .node (fun n => val b (f n)) hs.1 hs.2 hv ?_ (fun n _ => val_lt b (lt n hn)) ?_
    · intro n _
      have hh := he n
      rw [move _ hm] at hh ⊢
      exact ih n hn s (h.mono (lt n hn).le) (hb.mono (lt n hn).le) hh
    intro y hy hl
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hn hz
    obtain ⟨j,hj⟩ := fs_cof_omega _ hv.ot (limit_fs b hx hc 0).1 _ hy hl
    rw [(limit_fs b hx hc j).2] at hj
    have hh := fs_ot_lt hr.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
    obtain ⟨n,hv'⟩ := co _ hh.1 hh.2
    exact ⟨n,hj.le.trans (val_le b hv')⟩


def tower (b : T) : Nat → T
  | 0 => z
  | n+1 => val b (tower b n)

theorem tower_below (b : T) (n : Nat) : Below b (tower b n) := by
  induction n with
  | zero => exact Below.of_le (z_le _)
  | succ n ih =>
    intro y hy
    rcases le_or_gt y (tower b n) with h|h
    · exact ih _ h
    exact hy.trans_lt (val_lt b h)

theorem build_seed (ht : Tree M x) (s : Graft.Seed P b) (h : Large P x) (hb : Below b x)
    (hs : standard (put P M)) : Graft.Seed (put P M) (app b (part x)) ∧ Large (put P M) x :=
  after s h ht (build ht s h hb hs)

theorem rank (ht : Tree M x) (s : Graft.Seed P b) (h : Large P x) (hb : Below b x)
    (hs : standard (put P M)) :
    BMRank.rank (⟨_,hs⟩ : trio.State) = BMRank.value (val b x) :=
  by
    have hh := build ht s h hb hs
    rw [← hh.eval]
    apply (BMRank.of_tree (A := ⟨_,hs⟩) _).2
    unfold Certified
    change Tree (put P M) (evaluate (put P M))
    rw [hh.eval]; exact hh

#print axioms build_seed
#print axioms rank
end Ytosk.Inverse.Low

import Inverse.WeakTail

/-! # Insertion below a regular prefix without OT for its intermediate argument -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

theorem replace_ge (hy : Form y) : ∀ q ∈ summands (H s y), psi s y z ≤ q := by
  intro q hq
  rw [H,add_one_eq_app,← succ,hy.cut_eq,sub] at hq
  split at hq
  · exact add_summands_ge _ _ hq
  rw [sub,add_z_right] at hq
  exact (psi_lt_psi.mpr (.inl (lt_succ_self s)) : psi s y z < Om (succ s)).le.trans
    (le_of_not_gt (split_fst_ge _ _ q hq))

theorem preserve_ge (a : T) (hx : Form x) (h : ∀ q ∈ summands x, t ≤ q)
    (hb : ∀ q ∈ summands b, t ≤ q) : ∀ q ∈ summands (spArg a b x), t ≤ q := by
  induction x generalizing b with
  | z => exact hb
  | psi s y c _ _ ih =>
    obtain ⟨_,hy,hc,_⟩ := cons_iff.mp hx
    rw [spArg_cons]
    apply ih hc (fun q hq => h q (List.mem_cons_of_mem _ hq))
    intro q hq
    apply (h _ List.mem_cons_self).trans
    unfold step at hq
    split at hq
    · exact replace_ge hy q hq
    exact add_summands_ge _ _ hq

theorem Base.ge (s : Base P b) (h : ∀ q ∈ summands (Snoc.arg P), t ≤ q) :
    ∀ q ∈ summands b, t ≤ q := by
  rw [← s.normal]
  exact preserve_ge z (raw_form _) h (by simp [summands])

namespace Insert
open Low

theorem raw (s : Base P b) (h : Large P x) (ht : Tree M x)
    (hs : Std (put P M)) (hn : put P M ≠ SRO) :
    Snoc.arg (put P M) = app (Snoc.arg P) (part x) := by
  have hi := (sInvX_std' hs).resolve_left hn
  have he := prefix_terms (boundary s.atomic hi (Tower.inv ht))
    (show (put P M).take P.length = P by rw [form,List.take_left]) hs hn s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [Low.root_kids s.atomic hi,List.map_append,he,List.map_singleton,
    part_term (consistent hs hn) s.atomic hi ht]
  exact Weak.fold ((raw_form _).append (.of_ot (part_ot ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)))) h)

theorem val_ot (s : Base P b) (h : Large P x) (hx : isOT x = true)
    (hl : x < Om one) (hg : x < Low.val b x) : isOT (Low.val b x) = true := by
  have hh : ∀ q ∈ summands b, part x ≤ q := by
    exact s.ge h
  have ho := s.tree.data.2.2.ot
  have h1 := isOT_app_of (isOT_arg ho) (part_ot hx hl) hh
  have h2 : x < app b (part x) := by
    apply lt_of_lt_of_le hl
    cases b with
    | z => exact part_le _
    | psi a y c =>
      exact le_trans ((part_le _).trans (hh _ List.mem_cons_self))
        (head_le_self (app (psi a y c) (part x)))
  refine isOT_psi_iff.mpr ⟨rfl,h1,rfl,z_le _,?_⟩
  intro g ht
  rw [comps_app] at ht
  rcases List.mem_append.mp ht with ht|ht
  · exact lt_of_lt_of_le (comps_lt ho g ht) (le_app_self _ _)
  have hm : g = x ∨ g ∈ comps z x ∨ g = z := by
    simpa [part,comps,one,lt] using ht
  rcases hm with rfl|hm|rfl
  · exact h2
  · cases x with
    | z => contradiction
    | psi a d c =>
      have hle := lt_of_le_of_lt (head_le_self _) hg
      change psi a d z < psi z (app b _) z at hle
      rcases psi_lt_psi.mp hle with h0 | ⟨rfl,h0⟩ | ⟨_,_,h0⟩
      · exact (not_lt_z _ h0).elim
      · exact (comps_tail_le hx (le_refl (psi z d z)) g hm).trans_lt h0
      · exact (not_lt_z _ h0).elim
  exact (z_le _).trans_lt h2

theorem roots (s : Base P b) (h : Large P x) (ht : Tree M x) (hg : x < Low.val b x)
    (hs : Std (put P M)) (hn : put P M ≠ SRO) : Roots (put P M) (Low.val b x) := by
  exact s.extend (atomic s.atomic) hs hn (raw s h ht hs hn)
    (val_ot s h ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)) hg)

theorem after (s : Base P b) (h : Large P x) (ht : Tree M x) (hv : Tree (put P M) (Low.val b x)) :
    Base (put P M) (app b (part x)) ∧ Large (put P M) x := by
  have he := raw s h ht hv.data.1 hv.data.2.1
  have hl : Large (put P M) x := by
    unfold Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part x from List.mem_singleton.mp hq]
  exact ⟨⟨atomic s.atomic,hv,
    fun q hq => (part_le x).trans (hl q hq)⟩,hl⟩

theorem iterate (ht : Tree M x)
    (ih : ∀ {Q : Mat} {c : T}, Base Q c → Large Q x → Below c x →
      standard (put Q M) → Tree (put Q M) (Low.val c x))
    (s : Base P b) (h : Large P x) (hb : Below b x)
    (hs : ∀ n, standard (series P M n)) (n : Nat) :
    Base (series P M n) (arg b x n) ∧ Large (series P M n) x ∧ Below (arg b x n) x := by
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
    (s : Base P b) (h : Large P x) (hb : Below b x)
    (hs : standard (put P M)) : Tree (put P M) (Low.val b x) := by
  induction ht generalizing P b with
  | @node M x f std ne hr kids lt co ih =>
    have ht : Tree M x := .node f std ne hr kids lt co
    have hv := roots s h ht (hb _ le_rfl) hs.1 hs.2
    have he (n : Nat) : standard (expand (put P M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    by_cases hn : M = []
    · subst M
      rw [← ht.eval]
      rw [show put P [] = diag P by simp [form,block,diag,TRIO.shiftr01]] at hs ⊢
      exact Weak.advance s hs.1 hs.2
    by_cases hz : col M (M.length-1) = (0,0,0)
    · have hx : x = app (f 1) one := by rw [Groups.successor ht hn hz,(kids 1 hn).eval]
      have hi := iterate (kids 1 hn) (fun {Q c} => ih 1 hn (P := Q) (b := c))
        s (h.mono (lt 1 hn).le) (hb.mono (lt 1 hn).le)
        (fun n => by rw [← duplicate _ hn hz]; exact he _)
      have hc : Ytosk.cof (Low.val b x) = .omega := by rw [hx]; exact val_cof _ _ (cof_succ_arg _ _)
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
    refine .node (fun n => Low.val b (f n)) hs.1 hs.2 hv ?_ (fun n _ => val_lt b (lt n hn)) ?_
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



#print axioms build
end Insert

theorem Base.summit_tree (s : Base P b) (hp : Fixed.Regular P) :
    Tree (summit P) (Low.val b one) := by
  have ht : Tree [(0,0,0)] one := by
    have ht := Tree.two (.diag 0)
    rw [Interval.diag_val,if_pos rfl] at ht
    exact ht
  have hs := summit_std ⟨s.tree.data.1,s.tree.data.2.1⟩ hp
  have he : Low.put P [(0,0,0)] = summit P := by
    rw [Low.form,summit,diag,List.append_assoc];rfl
  rw [← he] at hs ⊢
  exact Insert.build ht s (s.strong hp).1 (Low.Below.of_le (hp.toLarge.pos s.tree).le) hs

#print axioms Base.summit_tree
end Ytosk.Inverse.Weak

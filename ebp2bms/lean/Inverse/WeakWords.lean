import Inverse.WeakFan

/-! # Forests of psi_1 above a prefix with a normalized root -/
namespace Ytosk.Inverse.Weak.Wood
open T Relation Forest Graft Woods
open Low (part Large)
open Stack (Tree Roots)
open Principal (standard)
variable {P M N : Mat} {x y b : T} {D : trio.State}

theorem small {d : Nat} (h : Word d M x) : x < Om two := by
  cases h with
  | ground ht => exact (val_lt_Om1 (Tower.val ht)).trans (by decide)
  | cons => exact psi_lt_psi_z_iff.mpr (.inl (by decide))

theorem bound (h : Word 1 M x) : head x ≤ part (Om two) := by
  cases h with
  | ground ht =>
    exact (head_le_self _).trans ((val_lt_Om1 (Tower.val ht)).le.trans (Low.part_le _))
  | cons hy _ => exact (Low.part_lt (small hy)).le


theorem raw (s : Base P b) (hl : ∀ q ∈ summands (Snoc.arg P), head x ≤ q) (hw : Word 1 M x)
    (hs : standard (P++M)) (ho : isOT (psi z (app b x) z) = true) :
    Snoc.arg (P++M) = app (Snoc.arg P) x := by
  by_cases hm : M = []
  · subst M
    have hz : x = z := by
      generalize hh : ([] : Mat) = R at hw
      cases hw with
      | ground ht =>
        have he' := congrArg List.length hh
        rw [Groups.lift_length,List.length_nil] at he'
        rw [← ht.eval,List.length_eq_zero_iff.mp he'.symm]; rfl
      | cons => contradiction
    rw [List.append_nil,hz,app_z_right]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M :=
    ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  obtain ⟨hsuf,hp⟩ := read hw hv ha hi (consistent hs.1 hs.2) (isOT_app_right (isOT_arg ho))
  have hb := protect s.atomic hw hi hm (by simpa [Groups.Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hy := (raw_form P).append (Form.of_ot (isOT_app_right (isOT_arg ho))) hl
  unfold Snoc.arg
  rw [split_children,List.map_append,hsuf,hh]
  exact Weak.fold hy

theorem denotation (s : Base P b) (hl : Large P (Om two)) (hr : Woods.Represents P b N y)
    (hs : standard N) (ho : isOT y = true) : Roots N y := by
  obtain ⟨M,x,hw,rfl,rfl⟩ := hr
  exact s.extend (hw.atomic s.atomic) hs.1 hs.2
    (raw s (fun q hq => (bound hw).trans (hl q hq)) hw hs ho) ho

theorem resolve (s : Base P b) (hl : Large P (Om two))
    (h : Woods.Represents P b D.1 y) (ho : isOT y = true) : Tree D.1 y := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing y with
  | h D ih =>
    have step : Induction P b D := fun E hE _ => ih E (BMRank.rank_lt_iff.mp hE)
    have hr := denotation s hl h D.2 ho
    rcases focus h with ⟨hd,rfl⟩|⟨A,d,F,hf,h'⟩
    · rw [hd]; exact s.tree
    rcases h' with ⟨hd,rfl⟩|⟨M,x,ht,hm,hd,rfl⟩
    · exact diagonal s.atomic hf hd hr step
    by_cases hz : col M (M.length-1) = (0,0,0)
    · cases hf with
      | root hw => exact outer_succ s.atomic hw ht hm hz hd hr step
      | child hp hw => exact inner_succ hp hw ht hm hz hd hr step
    exact continuity hf ht hm hz hd hr step

theorem limit_raw (s : Base P b) (h : Large P (Om two)) (hs : standard (limit P)) :
    Snoc.arg (limit P) = lastArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := prefix_terms (limit_boundary s.atomic hi)
    (show (limit P).take P.length = P by rw [limit,diag,List.append_assoc,List.take_left])
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(limit_kids s.atomic hi).1,List.map_append,he,List.map_singleton,
    end_value s.atomic hi (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (part (Om two)) = true)) h)

theorem ceiling_ot (hb : Om two ≤ b) (s : Base P b) (h : Large P (Om two)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, part (Om two) ≤ q := by
    exact s.ge h
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (part (Om two)) = true) hh
  have hl : Om two < lastArg b := by
    have hx := (app_lt_app_left_iff b).mpr (show z < part (Om two) from z_lt_psi _ _ _)
    rw [app_z_right] at hx; exact hb.trans_lt hx
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [lastArg,comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = Om two ∨ g = z := by
    change g ∈ [Om two,z,z,z,z] at h'; simpa using h'
  rcases he with rfl|rfl
  · exact hl
  exact (z_le _).trans_lt hl

theorem limit_tree (s : Base P b)
    (hb : Om two ≤ b) (h : Large P (Om two)) (hs : standard (limit P)) :
    Tree (limit P) (ceiling b) := by
  have hr : Roots (limit P) (ceiling b) := s.extend (limit_atomic s.atomic) hs.1 hs.2
    (limit_raw s h hs) (ceiling_ot hb s h)
  have hx (n : Nat) := fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩
  refine .node (fun n => psi z (app b (height n)) z) hs.1 hs.2 hr ?_ ?_ ?_
  · intro n _
    dsimp only
    cases n with
    | zero => rw [limit_expand,show Woods.branch 1 0 = [] from rfl,List.append_nil,
        show height 0 = z from rfl,app_z_right]; exact s.tree
    | succ n =>
      exact resolve (D := ⟨_,.exp (n+1) hs.1,expand_ne_SRO hs.1 _⟩) s h
        ⟨_,_,branch_word 1 (n+1),limit_expand P (n+1),rfl⟩
        (by rw [← limit_fs_eq]; exact (hx n).1)
  · intro n _
    dsimp only
    cases n with
    | zero =>
      rw [show height 0 = z from rfl,app_z_right]
      exact wrap_lt b (show z < part (Om two) from z_lt_psi _ _ _) |>
        fun hv => by simpa [wrap,ceiling,lastArg] using hv
    | succ n => rw [← limit_fs_eq]; exact (hx n).2
  intro y hy hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot (limit_cof b) _ hy hl
  rw [limit_fs_eq] at hn
  exact ⟨n+1,hn.le⟩


#print axioms resolve
#print axioms limit_tree
end Ytosk.Inverse.Weak.Wood

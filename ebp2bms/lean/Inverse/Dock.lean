import Inverse.ParadeGaps

/-! # Sequences of markers directly under the root -/
namespace Ytosk.Inverse.Dock
open T Levels Forest Mountain Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open BMRank (rank)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

def deck (L : Cargo) := unitRow 0 0 L
def term (L : Cargo) := psi z (weight L) z
def Represents (M : Mat) (t : T) := ∃ L, Bundle L ∧ M = deck L ∧ t = term L
def Result (M : Mat) (x : T) := After.Base M x ∧ Low.Range highM.1 M

theorem deck_snoc (L : Cargo) (M : Mat) (x : T) :
    deck (L ++ [(M,x)]) = deck L ++ box 1 0 M := by rw [deck,deck,unitRow,unitRow,row_snoc];rfl

theorem atomic (L : Cargo) : Atomic (deck L) := by
  refine ⟨by simp [deck,unitRow],?_⟩
  have hh : Badge.Layout 1 [] := ⟨by simp,by simp⟩
  rintro (_|i) hi hl
  · omega
  change 1 ≤ entry (row 1 0 L) 0 i
  simpa only [List.append_nil] using row_floor hh 0 L (i := i) (by rw [List.append_nil];exact Nat.lt_of_succ_lt_succ hl)

theorem arg (h : Bundle L) (hs : standard (deck L)) : Snoc.arg (deck L) = weight L := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have ha : Seat (deck L) 0 1 1 :=
    Seat.start (P := [(0,0,0)]) hi (by
      refine ⟨by decide,?_⟩;intro i hi hl;change i < 1 at hl;omega) rfl
  have hf : FinitePath (deck L) (valuation (deck L)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le,(consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl];rfl
  have hw : Window (deck L) 1 1 (row 1 0 L ++ []) := by
    refine ⟨by simp [deck,unitRow,Nat.add_comm],?_,by simp [deck,unitRow,Nat.add_comm]⟩
    simp [deck,unitRow,Nat.add_comm]
  have hh : Badge.Reading 1 [] z := by simpa [lift_nil] using Badge.ground Normal.empty_tree 1
  have he := (row_read hh h.sound h.ot hw ha rfl (fun _ h => .inl (Nat.succ.inj h).symm)
    hi (consistent hs.1 hs.2) hf).1
  rw [← hw.children_all ha rfl,app_z_right] at he
  rw [Snoc.arg,he];exact total h.ot

theorem roots (h : Bundle L) (hs : standard (deck L)) (ho : isOT (term L) = true) :
    Roots (deck L) (term L) := by
  have he := Snoc.root_formula (atomic L) hs.1 hs.2 (by rw [arg h hs];exact h.ot)
  have hh := sp_fold (weight L) z ho
  rw [sp_eq_spArg] at hh
  rw [arg h hs,(psi.inj hh).2.1] at he
  change (valuation (deck L)).o 0 = term L at he
  rw [← he]
  exact Forest.atom (consistent hs.1 hs.2) (atomic L) hs.1 hs.2 (by rw [he];exact ho)

theorem base (h : Bundle L) (ht : Tree (deck L) (term L)) : After.Base (deck L) (weight L) := by
  have he := arg h ⟨ht.data.1,ht.data.2.1⟩
  refine ⟨⟨atomic L,ht,by rw [he];exact h.ot,?_⟩,he⟩
  rw [he]
  exact fun _ hq => (show Om one ≤ Lift.W by decide).trans (weight_mem hq)

theorem Result.ready (h : Result M x) : Snoc.Ready M := Low.Range.seed h.1.seed

theorem extend_range {H : Mat → T → Prop} (hs : Solved P H D y) (hv : Snoc.Ready D.1)
    (hp : Low.Range highM.1 P)
    (hh : ∀ B : trio.State, rank B < rank D → ∀ {v}, H B.1 v → isOT v = true → Low.Range P B.1) :
    Low.Range highM.1 D.1 := by
  intro E hc he hl
  by_cases he' : TRIO.seqlex P E.1
  · rcases (Criterion.lex_le (A := E) (B := D) hl).eq_or_lt with hu|hu
    · rw [Common.injective hu];exact hv
    obtain ⟨B,hb,hb',v,hg,ho⟩ := hs.2 E hc.1 he' hu
    exact hh B hb' hg ho E hc he' (Criterion.not_lex hb)
  exact hp E hc he he'

theorem expand_empty (L : Cargo) (h : Sound L) (n : Nat) :
    expand (deck L ++ [(1,1,1)]) (n+1) = deck L ++ rises 1 1 L n := by
  have he := expand_rises [] 0 0 (n+1) h
  rw [rises_next] at he
  exact he

theorem rep (h : Bundle L) (ho : isOT (term L) = true) (n : Nat) :
    Rep (deck L) (weight L) (deck L ++ rises 1 1 L (n+1)) (psi z (shelf L n L) z) := by
  obtain ⟨_,hr⟩ := h.run (g := weight L) (a := z) (r := 0) (d := 1) ho (by decide)
    (.root ho) (.inr rfl) n
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [rises_end]
  exact ⟨_,_,hr.body,rfl,rfl⟩

theorem empty_solved (h : Bundle L) (hb : After.Base (deck L) (weight L))
    (he : D.1 = deck L ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app (weight L) Lift.W) z)) :
    Solved (deck L) (Rep (deck L) (weight L)) D (psi z (app (weight L) Lift.W) z) := by
  have hc : cof (app (weight L) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ho := hb.seed.tree.data.2.2.ot
  apply solved_seq (by rw [he];simp) hr (omega_psi z hc 0).1
  · intro n
    rw [he,expand_empty _ h.sound]
    refine ⟨_,rep h ho n,h.shelf_ot ho (.inr rfl) n,?_,?_⟩
    · rw [(omega_psi _ hc _).2,fs_app _ (by decide),fs_W]
      exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ he ho
  exact (Mountain.resolve hb he ho).1


theorem box_rep (h : Bundle L) (ht : Tree M x) (ho : isOT (app (weight L) (upper x)) = true) :
    Represents (deck L ++ box 1 0 M) (wrap (weight L) (upper x)) := by
  refine ⟨_,h.more ht ho,(deck_snoc ..).symm,?_⟩
  rw [term,weight_snoc];rfl

theorem move_solved (h : Bundle L) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) ≠ (0,0,0))
    (he : D.1 = deck L ++ box 1 0 M) (hr : Roots D.1 (wrap (weight L) (upper x)))
    (ih : Induct Represents D) :
    Solved highM.1 Represents D (wrap (weight L) (upper x)) := by
  obtain ⟨hc,hh⟩ := upper_limit (weight L) (Tower.limit_cof ht hm hz).2
  have hv : D.1 = (deck L ++ [(1,1,1)]) ++ liftBy 2 M := by rw [List.append_assoc];exact he
  apply Scheme.moving_solved _ ht hm hz hv hr ih
  refine ⟨by decide,(omega_psi _ hc 0).1,?_⟩
  intro n N hg
  have ho := (omega_ot (isOT_arg hr.ot) hc (n+1)).1
  rw [hh] at ho
  rw [List.append_assoc,wrap,(omega_psi _ hc _).2,hh]
  exact box_rep h hg ho

theorem repeat_solved (h : Bundle L) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck L ++ box 1 0 M) (hr : Roots D.1 (wrap (weight L) (upper x)))
    (ih : Induct Represents D) :
    Solved highM.1 Represents D (wrap (weight L) (upper x)) := by
  have hv := Groups.successor ht hm hz
  rw [hv] at hr ⊢
  have hp := upper_succ (weight L) (evaluate (expand M 1))
  have hc := (omega_psi z hp.cof 0).1
  apply solved_seq (by rw [he];simp [box]) hr hc _ ih
  intro n
  have ho := omega_ot hr.ot hc (n+2)
  rw [wrap,(omega_psi _ hp.cof _).2,upper_fs] at ho
  rw [he,box_step _ _ _ ht hm hz,wrap,(omega_psi _ hp.cof _).2]
  refine ⟨_,?_,ho.1,?_,ho.2⟩
  · refine ⟨_,h.more_copies (ht.child hm 1).1 (n+2) (isOT_arg ho.1),?_,?_⟩
    · rw [deck,deck,unitRow,unitRow,row_app,repeated_row];rfl
    rw [term,weight_app,repeated_weight]
  have hh := hp.fs_mono_nat' (by omega : n < n+2)
  rw [upper_fs _ _ (n+2)] at hh
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le

theorem done (h : Bundle L) (he : D.1 = deck L)
    (hs : Solved highM.1 Represents D (term L))
    (ih : ∀ E : trio.State, rank E < rank D → ∀ {S}, Bundle S → E.1 = deck S →
      isOT (term S) = true → Result E.1 (weight S)) : Result D.1 (weight L) := by
  have hb : After.Base D.1 (weight L) := by
    rw [he];exact base h (he ▸ hs.1)
  refine ⟨hb,extend_range hs (Low.Range.seed hb.seed) (fun _ _ hl hh => (hh hl).elim) ?_⟩
  rintro B hl _ ⟨S,hb',he',rfl⟩ ho
  exact (ih B hl hb' he' ho).2

theorem resolve (h : Bundle L) (he : D.1 = deck L) (ho : isOT (term L) = true) :
    Result D.1 (weight L) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing L with
  | h D rec =>
    have ih (E : trio.State) (hl : rank E < rank D) {S : Cargo} (hb : Bundle S)
        (he' : E.1 = deck S) (hot : isOT (term S) = true) :=
      rec E (BMRank.rank_lt_iff.mp hl) hb he' hot
    have hi : Induct Represents D := by
      rintro E hl _ ⟨S,hb,he',rfl⟩ hot
      exact (ih E hl hb he' hot).1.seed.tree
    have hr : Roots D.1 (term L) := by rw [he];exact roots h (he ▸ D.2) ho
    induction L using List.reverseRecOn with
    | nil =>
      rw [he]
      refine ⟨base h (Parade.line_tree 0),?_⟩
      intro E _ hl hh
      apply False.elim
      apply hh
      exact TRIO.seqlex_trans (show TRIO.seqlex (deck []) highM.1 from TRIO.seqlex_prefix
        (v := [(1,1,1)]) (by decide) _) hl
    | append_singleton L q _ =>
      obtain ⟨M,x⟩ := q
      have ht : Tree M x := h.sound _ (List.mem_append_right _ List.mem_cons_self)
      have he' := he.trans (deck_snoc ..)
      have hr' := hr
      rw [term,weight_snoc] at hr'
      by_cases hm : M = []
      · subst M
        have hx : x = z := by rw [← ht.eval];rfl
        subst x
        rw [box,lift_nil] at he'
        obtain ⟨E,hh⟩ := Groups.prefix_state he'
        have hl : rank E < rank D := Peel.lex.mpr (by rw [hh,he'];exact TRIO.seqlex_prefix (by simp) _)
        have hb : Result (deck L) (weight L) := by
          rw [term,weight_snoc] at ho
          rw [← hh];exact ih E hl h.left hh (ot_prefix ho)
        have hs := empty_solved h.left hb.1 he' hr'
        have hv : Tree (deck (L++[([],z)])) (term (L++[([],z)])) := by
          rw [← he,term,weight_snoc];exact hs.1
        have hu : After.Base D.1 (weight (L++[([],z)])) := by rw [he];exact base h hv
        refine ⟨hu,extend_range hs (Low.Range.seed hu.seed) hb.2 ?_⟩
        exact fun _ _ _ hg ho => Mountain.range hb.1 hg ho
      apply done h he _ ih
      rw [term,weight_snoc]
      by_cases hz : col M (M.length-1) = (0,0,0)
      · exact repeat_solved h.left ht hm hz he' hr' hi
      exact move_solved h.left ht hm hz he' hr' hi

#print axioms resolve
end Ytosk.Inverse.Dock

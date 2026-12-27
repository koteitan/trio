import Inverse.CrestCut

/-! # A row of markers after the first upgraded pair at the root -/
namespace Ytosk.Inverse.Port
open T Levels Forest Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open Mountain (Cargo box upper weight row shelf fs_W upper_limit upper_succ upper_fs
  repeated_weight repeated_row box_step)
open Dock (Result extend_range)
open BMRank (rank)
open Ramp (Rep)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

structure Loaded (L : Cargo) : Prop extends Valid L where
  ne : L ≠ []

def deck (L : Cargo) := unit 0 0 L
def term (L : Cargo) := psi z (value L) z
def Represents (M : Mat) (t : T) := ∃ L, Loaded L ∧ M = deck L ∧ t = term L

theorem deck_snoc (L : Cargo) (M : Mat) (x : T) :
    deck (L ++ [(M,x)]) = deck L ++ box 1 0 M := by rw [deck,deck,unit,unit,Mountain.row_snoc,List.append_assoc]

theorem atomic (L : Cargo) : Atomic (deck L) := by
  refine ⟨by simp [deck,unit,triple],?_⟩
  have hh : Badge.Layout 1 [] := ⟨by simp,by simp⟩
  rintro (_|i) hi hl
  · omega
  change 1 ≤ entry (train 1 0 L) 0 i
  simpa only [List.append_nil] using train_floor hh 0 L (i := i) (by rw [List.append_nil];exact Nat.lt_of_succ_lt_succ hl)

theorem arg (h : Loaded L) (hs : standard (deck L)) : Snoc.arg (deck L) = value L := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have ha : Deep.Place (deck L) ∅ 0 1 1 :=
    ⟨by decide,Nat.succ_le_of_lt (List.length_pos_iff.mpr (atomic _).1),rfl,
     by intro j hj hj';omega,fun j hj => by rw [Nat.eq_zero_of_le_zero hj.le];exact .inl rfl,by simp⟩
  have hf : Deep.Values (deck L) (valuation (deck L)) 0 := by
    intro q hq _
    rw [Nat.eq_zero_of_le_zero hq.le,(consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl];rfl
  have hw : Deep.Slice (deck L) ∅ 1 1 (train 1 0 L ++ []) := by
    rw [List.append_nil,show deck L = (0,0,0)::train 1 0 L from rfl]
    refine ⟨by simp [Nat.add_comm],?_,by simp [Nat.add_comm]⟩
    rw [Nat.add_comm,← List.length_cons (a := (0,0,0)),List.take_length];rfl
  have hh : Deep.Reading 1 [] z := by simpa [lift_nil] using Deep.ground Normal.empty_tree 1
  have he := (train_read hh h.sound h.ne h.first h.ot hw ha rfl rfl hi (consistent hs.1 hs.2) hf).1
  rw [← hw.children_all ha rfl,app_z_right] at he
  rw [Snoc.arg,he];exact Mountain.total h.ordered

theorem roots (h : Loaded L) (hs : standard (deck L)) (ho : isOT (term L) = true) :
    Roots (deck L) (term L) := by
  have he := Snoc.root_formula (atomic L) hs.1 hs.2 (by rw [arg h hs];exact h.ordered)
  have hh := sp_fold (value L) z ho
  rw [sp_eq_spArg] at hh
  rw [arg h hs,(psi.inj hh).2.1] at he
  change (valuation (deck L)).o 0 = term L at he
  rw [← he]
  exact Forest.atom (consistent hs.1 hs.2) (atomic L) hs.1 hs.2 (by rw [he];exact ho)

theorem base (h : Loaded L) (ht : Tree (deck L) (term L)) : After.Base (deck L) (value L) := by
  have he := arg h ⟨ht.data.1,ht.data.2.1⟩
  refine ⟨⟨atomic L,ht,by rw [he];exact h.ordered,?_⟩,he⟩
  rw [he]
  exact fun _ hq => (show Om one ≤ Lift.W by decide).trans (Mountain.weight_mem hq)

theorem expand_empty (L : Cargo) (h : Sound L) (n : Nat) :
    expand (deck L ++ [(1,1,1)]) (n+1) = deck L ++ rises 1 1 L n := by
  have he := expand_rises [] 0 0 (n+1) h
  rw [rises_next] at he
  exact he

theorem rep (h : Loaded L) (ho : isOT (term L) = true) (n : Nat) :
    Rep (deck L) (value L) (deck L ++ rises 1 1 L (n+1)) (psi z (shelf (load L) n (load L)) z) := by
  obtain ⟨_,hr⟩ := h.climb h.ne (g := value L) (a := z) (r := 0) (d := 1) ho (by decide)
    (.root ho) (.inr rfl) n (.ship h.toValid h.ne)
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [rises_end]
  exact ⟨_,_,hr.body,by simp [path,unit,train,triple,Normal.block,Nat.add_comm];omega,rfl⟩

theorem empty_solved (h : Loaded L) (hb : After.Base (deck L) (value L))
    (he : D.1 = deck L ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app (value L) Lift.W) z)) :
    Solved (deck L) (Rep (deck L) (value L)) D (psi z (app (value L) Lift.W) z) := by
  have hc : cof (app (value L) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ho := hb.seed.tree.data.2.2.ot
  apply solved_seq (by rw [he];simp) hr (omega_psi z hc 0).1
  · intro n
    rw [he,expand_empty _ h.sound]
    refine ⟨_,rep h ho n,h.shelf_ot ho (.inr rfl),?_,?_⟩
    · rw [(omega_psi _ hc _).2,fs_app _ (by decide),fs_W]
      exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ he ho
  exact (Ramp.resolve hb he ho).1


theorem box_rep (h : Valid L) (ht : Tree M x) (hn : M ≠ []) (ho : isOT (app (value L) (upper x)) = true) :
    Represents (deck L ++ box 1 0 M) (wrap (value L) (upper x)) := by
  refine ⟨_,⟨h.more ht (.inr hn) ho,by simp⟩,(deck_snoc ..).symm,?_⟩
  rw [term,value_more];rfl

theorem move_solved (h : Valid L) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) ≠ (0,0,0))
    (he : D.1 = deck L ++ box 1 0 M) (hr : Roots D.1 (wrap (value L) (upper x)))
    (ih : Induct Represents D) :
    Solved highM.1 Represents D (wrap (value L) (upper x)) := by
  obtain ⟨hc,hh⟩ := upper_limit (value L) (Tower.limit_cof ht hm hz).2
  have hv : D.1 = (deck L ++ [(1,1,1)]) ++ liftBy 2 M := by rw [List.append_assoc];exact he
  apply Scheme.moving_solved _ ht hm hz hv hr ih
  refine ⟨by decide,(omega_psi _ hc 0).1,?_⟩
  intro n N hg
  have ho := (omega_ot (isOT_arg hr.ot) hc (n+1)).1
  rw [hh] at ho
  rw [List.append_assoc,wrap,(omega_psi _ hc _).2,hh]
  exact box_rep h hg (nonempty hg (Tower.limit_cof ht hm hz).2) ho

theorem repeat_solved (h : Valid L) (hn : L ≠ [] ∨ expand M 1 ≠ []) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck L ++ box 1 0 M) (hr : Roots D.1 (wrap (value L) (upper x)))
    (ih : Induct Represents D) :
    Solved highM.1 Represents D (wrap (value L) (upper x)) := by
  have hv := Groups.successor ht hm hz
  rw [hv] at hr ⊢
  have hp := upper_succ (value L) (evaluate (expand M 1))
  have hc := (omega_psi z hp.cof 0).1
  apply solved_seq (by rw [he];simp [box]) hr hc _ ih
  intro n
  have ho := omega_ot hr.ot hc (n+2)
  rw [wrap,(omega_psi _ hp.cof _).2,upper_fs] at ho
  rw [he,box_step _ _ _ ht hm hz,wrap,(omega_psi _ hp.cof _).2]
  refine ⟨_,?_,ho.1,?_,ho.2⟩
  · refine ⟨_,⟨h.copies (ht.child hm 1).1 hn (n+2) (isOT_arg ho.1),by simp [Mountain.repeated]⟩,?_,?_⟩
    · rw [deck,deck,unit,unit,Mountain.row_app,repeated_row,List.append_assoc]
    rw [term,value_append,repeated_weight]
  have hh := hp.fs_mono_nat' (by omega : n < n+2)
  rw [upper_fs _ _ (n+2)] at hh
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le

theorem done (h : Loaded L) (he : D.1 = deck L)
    (hs : Solved highM.1 Represents D (term L))
    (ih : ∀ E : trio.State, rank E < rank D → ∀ {S}, Loaded S → E.1 = deck S →
      isOT (term S) = true → Result E.1 (value S)) : Result D.1 (value L) := by
  have hb : After.Base D.1 (value L) := by
    rw [he];exact base h (he ▸ hs.1)
  refine ⟨hb,extend_range hs (Low.Range.seed hb.seed) (fun _ _ hl hh => (hh hl).elim) ?_⟩
  rintro B hl _ ⟨S,hb',he',rfl⟩ ho
  exact (ih B hl hb' he' ho).2

theorem resolve (h : Loaded L) (he : D.1 = deck L) (ho : isOT (term L) = true) :
    Result D.1 (value L) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing L with
  | h D rec =>
    have ih (E : trio.State) (hl : rank E < rank D) {S : Cargo} (hb : Loaded S)
        (he' : E.1 = deck S) (hot : isOT (term S) = true) :=
      rec E (BMRank.rank_lt_iff.mp hl) hb he' hot
    have hi : Induct Represents D := by
      rintro E hl _ ⟨S,hb,he',rfl⟩ hot
      exact (ih E hl hb he' hot).1.seed.tree
    have hr : Roots D.1 (term L) := by rw [he];exact roots h (he ▸ D.2) ho
    induction L using List.reverseRecOn with
    | nil => exact (h.ne rfl).elim
    | append_singleton L q _ =>
      obtain ⟨M,x⟩ := q
      have ht : Tree M x := h.sound _ (List.mem_append_right _ List.mem_cons_self)
      have he' := he.trans (deck_snoc ..)
      have hr' := hr
      rw [term,value_more] at hr'
      by_cases hm : M = []
      · subst M
        have hx : x = z := by rw [← ht.eval];rfl
        subst x
        rw [box,lift_nil] at he'
        obtain ⟨E,hh⟩ := Groups.prefix_state he'
        have hl : rank E < rank D := Peel.lex.mpr (by rw [hh,he'];exact TRIO.seqlex_prefix (by simp) _)
        have hh' : Loaded L := ⟨h.toValid.left,by intro hu;subst L;exact h.first _ _ rfl rfl⟩
        have hb : Result (deck L) (value L) := by
          rw [term,value_more] at ho
          rw [← hh];exact ih E hl hh' hh (ot_prefix ho)
        have hs := empty_solved hh' hb.1 he' hr'
        have hv : Tree (deck (L++[([],z)])) (term (L++[([],z)])) := by
          rw [← he,term,value_more];exact hs.1
        have hu : After.Base D.1 (value (L++[([],z)])) := by rw [he];exact base h hv
        refine ⟨hu,extend_range hs (Low.Range.seed hu.seed) hb.2 ?_⟩
        exact fun _ _ _ hg ho => Ramp.range hb.1 hg ho
      by_cases hz : col M (M.length-1) = (0,0,0)
      · by_cases hn : L ≠ [] ∨ expand M 1 ≠ []
        · apply done h he _ ih
          rw [term,value_more]
          exact repeat_solved h.toValid.left hn ht hm hz he' hr' hi
        push Not at hn
        obtain ⟨rfl,hv⟩ := hn
        have hx := Groups.successor ht hm hz
        have hm' : M = [(0,0,0)] := by
          have := List.length_pos_iff.mpr hm
          have hc : M[M.length-1] = (0,0,0) := by
            simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
          have he : M = expand M 1 ++ [(0,0,0)] := by
            rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
          rwa [hv,List.nil_append] at he
        rw [hv] at hx
        subst M x
        rw [he]
        exact ⟨base h Crest.summit_tree,Crest.full_range⟩
      apply done h he _ ih
      rw [term,value_more]
      exact move_solved h.toValid.left ht hm hz he' hr' hi

#print axioms resolve
end Ytosk.Inverse.Port

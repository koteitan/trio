import Inverse.ArchRows

/-! # Nonempty arguments after a mixed prefix -/
namespace Ytosk.Inverse.Arch
open T Levels Forest Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open Mountain (Cargo box upper weight row shelf fs_W upper_limit upper_succ upper_fs
  repeated_weight repeated_row box_step bare)
open Dock (Result extend_range)
open BMRank (rank)
open Fan (read_base)
open Weak.Upper (threshold)
open Ramp (prior ridge)
open March (Read base)
variable {k n h : Nat} {m : Count} {D E : trio.State} {L S U V : Cargo} {P M Q : Mat} {x b y t : T}

def Ready (m : Count) := BegunAt m ∧ 0 < m.triples

open Mountain (repeated)
open Port (First)

structure Valid (m : Count) (L : Cargo) : Prop where
  sound : Sound L
  first : First L
  ordered : isOT (cost m L) = true

structure Loaded (m : Count) (L : Cargo) : Prop extends Valid m L where
  ne : L ≠ []

theorem Valid.nil (m : Count) : Valid m [] :=
  ⟨by simp [Sound],by simp [First],by rw [cost_nil];exact mult_ot _⟩

theorem Valid.left (h : Valid m (L++S)) : Valid m L := by
  have ho := h.ordered
  rw [cost_app] at ho
  exact ⟨fun p hp => h.sound _ (List.mem_append_left _ hp),h.first.left,isOT_app_left ho⟩

theorem Valid.more (h : Valid m L) (ht : Tree M x) (hn : M ≠ [])
    (ho : isOT (app (cost m L) (upper x)) = true) : Valid m (L++[(M,x)]) := by
  refine ⟨?_,?_,by rw [cost_more];exact ho⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.sound p hp
    rw [List.mem_singleton.mp hp];exact ht
  cases L with
  | nil => rintro p S hh;cases hh;exact hn
  | cons => exact h.first.extend (by simp)

theorem Valid.copies (h : Valid m L) (ht : Tree M x) (hn : L ≠ [] ∨ M ≠ []) (n : Nat)
    (ho : isOT (app (cost m L) (mulT (upper x) n)) = true) : Valid m (L++repeated M x n) := by
  refine ⟨?_,?_,by rw [cost_app,repeated_weight];exact ho⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.sound p hp
    obtain rfl := (List.mem_replicate.mp hp).2
    exact ht
  rcases hn with hn|hn
  · exact h.first.extend hn
  cases L with
  | nil =>
    cases n with
    | zero => simp [First,repeated]
    | succ n => rintro p S hh;cases hh;exact hn
  | cons => exact h.first.extend (by simp)

theorem Valid.bundle (h : Valid m L) (g : T) (r : Nat) : Bundle g m r L := by
  refine Arch.bundle ?_ ?_ h.ordered (.inr h.first)
  · intro p hp
    have ht := h.sound _ hp
    simpa [Groups.lift_shift,TRIO.shiftr01] using
      Body.mk (Run.sky (g := g) (d := 0)) ht ht.data.2.2.ot
  intro p hp
  exact (val_lt_Om1 (Tower.val (h.sound _ hp))).trans_le ((le_psi_sub (Deep.one_le r)).trans
    (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).lt_of_ne (mass _ _).ne.symm⟩)).le)

def deck (m : Count) (L : Cargo) := unit 0 0 m L
def term (m : Count) (L : Cargo) := psi z (cost m L) z
def Represents (m : Count) (M : Mat) (t : T) := ∃ L, Loaded m L ∧ M = deck m L ∧ t = term m L

theorem deck_snoc (m : Count) (L : Cargo) (M : Mat) (x : T) :
    deck m (L ++ [(M,x)]) = deck m L ++ box 1 0 M := by
  simp [deck,unit,Mountain.row_snoc]

theorem Loaded.read (h : Loaded m L) : March.Read 0 0 (train 1 0 m L) (cost m L) := by
  have hh := March.loaded (r:=0) (k:=m.pairs) (March.empty 1) h.sound h.ne h.first
    (isOT_app_right h.ordered)
  rw [List.append_nil,app_z_right] at hh
  rw [train,chain,List.append_assoc]
  refine ⟨_,prepend hh m.triples,?_⟩
  have ho := Mountain.total h.ordered
  rw [cost,carry,amount,app_assoc,summands_app] at ho
  rw [cost,carry,amount,app_assoc];exact ho

theorem Loaded.base (h : Loaded m L) (ht : Tree (deck m L) (term m L)) :
    After.Base (deck m L) (cost m L) := read_base h.read ht (fun _ hq => cost_mem hq)

theorem seq_tag (m : Count)(n : Nat) :
    fs (wrap (cost (inc m) []) (upper one)) (natT n) = psi z (snow m n) z := by
  have hc : cof (app (cost (inc m) []) (upper one)) = .omega := by
    rw [cof_app _ (by simp [upper])];rfl
  rw [wrap,(omega_psi _ hc _).2,fs_app _ (by simp [upper]),
    show fs (upper one) (natT n) = Mountain.pile n from fs_succ_arg wT z n,
    cost_nil,snow,cost,carry,Mountain.bare_weight]

theorem tagged (hb : Begun m) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck (inc m) [] ++ box 1 0 M) (hr : Roots D.1 (wrap (cost (inc m) []) (upper x)))
    (hv : expand M 1 = []) (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (wrap (cost (inc m) []) (upper x)) ∧ Low.Range highM.1 D.1 := by
  have hx := Groups.successor ht hm hz
  rw [hv] at hx
  change x = one at hx
  rw [hx] at hr ⊢
  have hc : cof (wrap (cost (inc m) []) (upper one)) = .omega := by
    apply (omega_psi _ _ 0).1
    rw [cof_app _ (by simp [upper])];rfl
  let H := fun P y => ∃ n, P = rowAt m n ∧ y = psi z (snow m n) z
  have hs : Solved highM.1 H D (wrap (cost (inc m) []) (upper one)) := by
    apply Scheme.solved_seq (by rw [he];simp [box]) hr hc
    · intro n
      have hu := (omega_ot hr.ot hc (n+1)).2
      have hl := Nested.increasing hc (Nat.lt_succ_self n)
      dsimp only at hl
      rw [seq_tag] at hu
      rw [seq_tag,seq_tag] at hl
      rw [seq_tag]
      refine ⟨_,⟨n+1,?_,rfl⟩,snow_root _ _,hl.le,hu⟩
      rw [he,box_step _ _ _ ht hm hz,hv,← repeated_row _ _ _ z]
      simp [deck,rowAt,unit,row,bare,repeated]
    rintro E _ _ ⟨n,hh,rfl⟩ _
    rw [hh];exact (rows hb (hh ▸ E.2)).1.seed.tree
  refine ⟨hs.1,extend_range hs ⟨by unfold Certified;rw [hs.1.eval];exact hs.1,ha⟩
    (Low.Range.refl _) ?_⟩
  rintro E _ _ ⟨n,hh,_⟩ _
  rw [hh];exact (rows hb (hh ▸ E.2)).2

theorem seq_plain (h : Nat)(n : Nat) :
    fs (wrap (cost (start (h+1)) []) (upper one)) (natT n) = psi z (plainArg h n) z := by
  have hc : cof (app (cost (start (h+1)) []) (upper one)) = .omega := by
    rw [cof_app _ (by simp [upper])];rfl
  rw [wrap,(omega_psi _ hc _).2,fs_app _ (by simp [upper]),
    show fs (upper one) (natT n) = Mountain.pile n from fs_succ_arg wT z n,
    cost_nil,plainArg,cost,carry,Mountain.bare_weight]

theorem tagged_plain (hb : BegunAt (start (h+1))) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck (start (h+1)) [] ++ box 1 0 M) (hr : Roots D.1 (wrap (cost (start (h+1)) []) (upper x)))
    (hv : expand M 1 = []) (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (wrap (cost (start (h+1)) []) (upper x)) ∧ Low.Range highM.1 D.1 := by
  have hx := Groups.successor ht hm hz
  rw [hv] at hx
  change x = one at hx
  rw [hx] at hr ⊢
  have hc : cof (wrap (cost (start (h+1)) []) (upper one)) = .omega := by
    apply (omega_psi _ _ 0).1
    rw [cof_app _ (by simp [upper])];rfl
  let H := fun P y => ∃ n, P = plain h n ∧ y = psi z (plainArg h n) z
  have hs : Solved highM.1 H D (wrap (cost (start (h+1)) []) (upper one)) := by
    apply Scheme.solved_seq (by rw [he];simp [box]) hr hc
    · intro n
      have hu := (omega_ot hr.ot hc (n+2)).2
      have hl := Nested.increasing hc (show n < n+2 by omega)
      dsimp only at hl
      rw [seq_plain] at hu
      rw [seq_plain,seq_plain] at hl
      rw [seq_plain]
      refine ⟨_,⟨n+2,?_,rfl⟩,plain_root _ _,hl.le,hu⟩
      rw [he,box_step _ _ _ ht hm hz,hv,← repeated_row _ _ _ z]
      simp [deck,plain,unit,row,bare,repeated]
    rintro E _ _ ⟨n,hh,rfl⟩ _
    rw [hh];exact (plain_rows hb (hh ▸ E.2)).1.seed.tree
  refine ⟨hs.1,extend_range hs ⟨by unfold Certified;rw [hs.1.eval];exact hs.1,ha⟩
    (Low.Range.refl _) ?_⟩
  rintro E _ _ ⟨n,hh,_⟩ _
  rw [hh];exact (plain_rows hb (hh ▸ E.2)).2

theorem box_rep (h : Valid m L) (ht : Tree M x) (hn : M ≠ []) (ho : isOT (app (cost m L) (upper x)) = true) :
    (Represents m) (deck m L ++ box 1 0 M) (wrap (cost m L) (upper x)) := by
  refine ⟨_,⟨h.more ht hn ho,by simp⟩,(deck_snoc ..).symm,?_⟩
  rw [term,cost_more];rfl

theorem move_solved (h : Valid m L) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) ≠ (0,0,0))
    (he : D.1 = deck m L ++ box 1 0 M) (hr : Roots D.1 (wrap (cost m L) (upper x)))
    (ih : Induct (Represents m) D) :
    Solved highM.1 (Represents m) D (wrap (cost m L) (upper x)) := by
  obtain ⟨hc,hh⟩ := upper_limit (cost m L) (Tower.limit_cof ht hm hz).2
  have hv : D.1 = (deck m L ++ [(1,1,1)]) ++ liftBy 2 M := by rw [List.append_assoc];exact he
  apply Scheme.moving_solved _ ht hm hz hv hr ih
  refine ⟨by decide,(omega_psi _ hc 0).1,?_⟩
  intro n N hg
  have ho := (omega_ot (isOT_arg hr.ot) hc (n+1)).1
  rw [hh] at ho
  rw [List.append_assoc,wrap,(omega_psi _ hc _).2,hh]
  exact box_rep h hg (by intro he;rw [he] at hg;exact Normal.omega_pos (Tower.limit_cof ht hm hz).2 n hg.eval.symm) ho

theorem repeat_solved (h : Valid m L) (hn : L ≠ [] ∨ expand M 1 ≠ []) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck m L ++ box 1 0 M) (hr : Roots D.1 (wrap (cost m L) (upper x)))
    (ih : Induct (Represents m) D) :
    Solved highM.1 (Represents m) D (wrap (cost m L) (upper x)) := by
  have hv := Groups.successor ht hm hz
  rw [hv] at hr ⊢
  have hp := upper_succ (cost m L) (evaluate (expand M 1))
  have hc := (omega_psi z hp.cof 0).1
  apply Scheme.solved_seq (by rw [he];simp [box]) hr hc _ ih
  intro n
  have ho := omega_ot hr.ot hc (n+2)
  rw [wrap,(omega_psi _ hp.cof _).2,upper_fs] at ho
  rw [he,box_step _ _ _ ht hm hz,wrap,(omega_psi _ hp.cof _).2]
  refine ⟨_,?_,ho.1,?_,ho.2⟩
  · refine ⟨_,⟨h.copies (ht.child hm 1).1 hn (n+2) (isOT_arg ho.1),by simp [Mountain.repeated]⟩,?_,?_⟩
    · simp [deck,unit,Mountain.row_app,repeated_row]
    rw [term,cost_app,repeated_weight]
  have hh := hp.fs_mono_nat' (by omega : n < n+2)
  rw [upper_fs _ _ (n+2)] at hh
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)).le

theorem done (h : Loaded m L) (he : D.1 = deck m L)
    (hs : Solved highM.1 (Represents m) D (term m L))
    (ih : ∀ E : trio.State, rank E < rank D → ∀ {S}, Loaded m S → E.1 = deck m S →
      isOT (term m S) = true → Result E.1 (cost m S)) : Result D.1 (cost m L) := by
  have hb : After.Base D.1 (cost m L) := by
    rw [he];exact h.base (he ▸ hs.1)
  refine ⟨hb,extend_range hs (Low.Range.seed hb.seed) (fun _ _ hl hh => (hh hl).elim) ?_⟩
  rintro B hl _ ⟨S,hb',he',rfl⟩ ho
  exact (ih B hl hb' he' ho).2

theorem resolve_deck (hb0 : Ready m) (h : Loaded m L) (he : D.1 = deck m L) (ho : isOT (term m L) = true) :
    Result D.1 (cost m L) := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing L with
  | h D rec =>
    have ih (E : trio.State) (hl : rank E < rank D) {S : Cargo} (hb : Loaded m S)
        (he' : E.1 = deck m S) (hot : isOT (term m S) = true) :=
      rec E (BMRank.rank_lt_iff.mp hl) hb he' hot
    have hi : Induct (Represents m) D := by
      rintro E hl _ ⟨S,hb,he',rfl⟩ hot
      exact (ih E hl hb he' hot).1.seed.tree
    have hr : Roots D.1 (term m L) := by rw [he];exact h.read.roots (show standard (deck m L) from he ▸ D.2) ho
    have ha : isOT (Snoc.arg D.1) = true := by
      rw [he];rw [show Snoc.arg (deck m L) = cost m L from h.read.arg (show standard (deck m L) from he ▸ D.2)]; exact h.ordered
    induction L using List.reverseRecOn with
    | nil => exact (h.ne rfl).elim
    | append_singleton L q _ =>
      obtain ⟨M,x⟩ := q
      have ht : Tree M x := h.sound _ (List.mem_append_right _ List.mem_cons_self)
      have he' := he.trans (deck_snoc ..)
      have hr' := hr
      rw [term,cost_more] at hr'
      by_cases hm : M = []
      · subst M
        have hx : x = z := by rw [← ht.eval];rfl
        subst x
        rw [box,lift_nil] at he'
        obtain ⟨E,hh⟩ := Groups.prefix_state he'
        have hl : rank E < rank D := Peel.lex.mpr (by rw [hh,he'];exact TRIO.seqlex_prefix (by simp) _)
        have hh' : Loaded m L := ⟨h.toValid.left,by intro hu;subst L;exact h.first _ _ rfl rfl⟩
        have hb : Result (deck m L) (cost m L) := by
          rw [term,cost_more] at ho
          rw [← hh];exact ih E hl hh' hh (ot_prefix ho)
        have hg := ((hh'.toValid.bundle (cost m L) 0).band (.inr hh'.ne))
        obtain ⟨ht',hl'⟩ := carried hg rfl hh'.sound hb he' hr' ha
        refine ⟨?_,hl'⟩
        rw [he];apply h.base;rw [← he,term,cost_more];exact ht'
      by_cases hz : col M (M.length-1) = (0,0,0)
      · by_cases hn : L ≠ [] ∨ expand M 1 ≠ []
        · apply done h he _ ih
          rw [term,cost_more]
          exact repeat_solved h.toValid.left hn ht hm hz he' hr' hi
        push Not at hn
        obtain ⟨rfl,hv⟩ := hn
        have ht0 : Tree D.1 (wrap (cost m []) (upper x)) ∧ Low.Range highM.1 D.1 := by
          by_cases hp : m.pairs = 0
          · obtain ⟨j,n⟩ := m
            change n = 0 at hp
            subst n
            cases j with
            | zero => exact (Nat.lt_irrefl 0 hb0.2).elim
            | succ j => exact tagged_plain (h:=j) hb0.1 ht hm hz he' hr' hv ha
          obtain ⟨k,rfl⟩ := Arch.split hp
          have hb : Begun k := by
            have hh := hb0.1
            rw [BegunAt,if_neg (by simp [inc])] at hh
            exact hh
          exact tagged hb ht hm hz he' hr' hv ha
        obtain ⟨ht',hl'⟩ := ht0
        refine ⟨?_,hl'⟩
        rw [he];apply h.base;rw [← he,term,cost_more];exact ht'
      apply done h he _ ih
      rw [term,cost_more]
      exact move_solved h.toValid.left ht hm hz he' hr' hi

#print axioms resolve_deck
end Ytosk.Inverse.Arch

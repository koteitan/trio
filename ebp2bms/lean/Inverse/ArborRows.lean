import Inverse.ArborResolve

/-! # The root with two independent repetition counts -/
namespace Ytosk.Inverse.Arbor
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

def line (m : Count) := base (chain 1 0 m)
def tail (m : Count) := line m ++ [(1,1,1)]
def value (m : Count) := psi z (peak m 0) z
def mark (m : Count) := psi z (amount (inc m)) z

theorem after (m : Count) : line (inc m) = tail m ++ [(2,1,0)] := by
  rw [line,chain_end,tail,line,List.append_assoc];rfl

theorem before (m : Count) (hh : standard (line (inc m))) : standard (tail m) := by
  rw [after] at hh
  simpa using Sibling.take (i := (tail m).length) hh

theorem line_read (m : Count) : Read 0 0 (chain 1 0 (inc m)) (peak m 0) := by
  simpa using read_peak (m := m) (r := 0) (March.empty 1) (by simpa using peak_ot m 0)

theorem line_roots (m : Count) (hs : standard (line (inc m))) : Roots (line (inc m)) (value m) :=
  (line_read m).roots hs (prior_ot m 0)

theorem expand_tail (m : Count) (n : Nat) :
    expand (tail m) (n+1) = line m ++ rises 1 1 m [] n := by
  have he := expand_bare [] 0 0 m (n+1) (L := []) (by simp [Groups.Sound])
  rw [rises_next] at he
  simpa [tail,line,March.base,unit,row] using he

theorem mark_limit (m : Count) : cof (mark m) = .omega := by
  rw [mark,amount_inc]
  exact (omega_psi _ (by rw [cof_app _ (show ridge ≠ z by decide)];rfl) 0).1

theorem seq (m : Count) (n : Nat) : fs (mark m) (natT (n+1)) = psi z (peak m n) z := by
  rw [mark,amount_inc,
    (omega_psi z (show cof (app (amount m) ridge) = .omega by
      rw [cof_app _ (show ridge ≠ z by decide)];rfl) _).2,fs_app _ (show ridge ≠ z by decide)]
  change psi z (app (amount m) (fs (upper Lift.W) (natT (n+1)))) z = _
  rw [upper,(omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl

theorem exhaust (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true)
    (ha : Atomic E.1) (hp : TRIO.seqlex P E.1) (he : rank E ≤ rank D) :
    Rep P b E.1 (evaluate E.1) ∧ isOT (evaluate E.1) = true := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    obtain ⟨ht,hc⟩ := resolve s h ho
    rcases he.eq_or_lt with h'|h'
    · rw [Common.injective h',ht.eval];exact ⟨h,ho⟩
    obtain ⟨B,hb,hh,v,hv,hv'⟩ := hc E ha hp h'
    exact rec B (BMRank.rank_lt_iff.mp hh) hv hv' hb

theorem range (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Low.Range P D.1 := by
  intro E hc hp he
  obtain ⟨hr,hv⟩ := exhaust s h ho hc.1 hp (Criterion.lex_le he)
  exact ⟨(resolve s hr hv).1,(hr.data s E.2 hv).2.1⟩

#print axioms resolve
#print axioms range
end Ytosk.Inverse.Arbor

/-! # Empty markers after either kind of block -/
namespace Ytosk.Inverse.Arbor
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

theorem rise_rep (h : Band (weight U) m 0 U V) (ho : isOT (psi z (weight U) z) = true)
    (P : Mat) (n : Nat) :
    Rep P (weight U) (P ++ rises 1 1 m V (n+1)) (psi z (shelf U n U) z) := by
  obtain ⟨_,hr⟩ := h.climb (r := 0) le_rfl (a := z) (d := 1) ho (by decide)
    (.root ho) (.inr rfl) n (h.run _ _ (Nat.zero_le _))
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [rises_end]
  exact ⟨_,_,hr.body,by simp [path,unit,train,Normal.block,Nat.add_comm],rfl⟩

theorem advance (h : Band (weight U) m 0 U V) (hs : Sound V)
    (hb : Result (unit 0 0 m V) (weight U))
    (he : D.1 = unit 0 0 m V ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app (weight U) Lift.W) z))
    (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (psi z (app (weight U) Lift.W) z) ∧ Low.Range highM.1 D.1 := by
  have hc : cof (app (weight U) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ho := hb.1.seed.tree.data.2.2.ot
  have hv : Solved (unit 0 0 m V) (Rep (unit 0 0 m V) (weight U)) D
      (psi z (app (weight U) Lift.W) z) := by
    apply Scheme.solved_seq (by rw [he];simp) hr (omega_psi z hc 0).1
    · intro n
      have hh := expand_bare [] 0 0 m (n+2) hs
      rw [rises_next] at hh
      simp only [List.nil_append,Nat.zero_add] at hh
      rw [he,hh]
      refine ⟨_,rise_rep h ho _ n,h.shelf_ot (Nat.zero_le _) ho (.inr rfl),?_,?_⟩
      · rw [(omega_psi _ hc _).2,fs_app _ (by decide),fs_W]
        exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
      exact wrap_lt _ (Normal.small_node n _)
    intro E _ _ he ho
    exact (resolve hb.1 he ho).1
  exact ⟨hv.1,extend_range hv ⟨by unfold Certified;rw [hv.1.eval];exact hv.1,ha⟩ hb.2
    (fun _ _ _ hg ho => Arbor.range hb.1 hg ho)⟩

theorem carried (h : Band x m 0 (load m S) V) (hx : x = cost m S) (hs : Sound V)
    (hb : Result (unit 0 0 m V) x)
    (he : D.1 = unit 0 0 m V ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app x Lift.W) z))
    (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (psi z (app x Lift.W) z) ∧ Low.Range highM.1 D.1 := by
  rw [← load_eq] at hx
  subst x;exact advance h hs hb he hr ha

def rootFace (m : Count)(n : Nat) := chain 1 0 (inc m) ++ (1,1,1)::row 1 0 (bare n)

def rowAt (m : Count)(n : Nat) := unit 0 0 (inc m) (bare (n+1))
theorem row_eq (m : Count)(n : Nat) : rowAt m n = March.base (rootFace m n) := by
  simp [rowAt,unit,March.base,rootFace,Mountain.bare_row,Mountain.tags,List.replicate_succ]

theorem row_next (m : Count)(n : Nat) : rowAt m (n+1) = rowAt m n ++ [(1,1,1)] := by
  simp [rowAt,unit,Mountain.bare_row,Mountain.tags,List.replicate_succ']

theorem flagged {d r : Nat} {L : Mat} {a : T} (h : Deep.Reading (d+1) L a)
    (ho : isOT (app (snow m n) a) = true) :
    Read d r (chain (d+1) r (inc m) ++ (d+1,r+1,1)::row (d+1) r (bare n) ++ L) (app (snow m n) a) := by
  rw [chain_end,List.append_assoc,List.append_assoc,← List.append_assoc (Port.core _ _),
    chain,List.append_assoc]
  refine ⟨_,prepend ((March.flagged h r n).extend m.pairs) m.blocks,?_⟩
  rw [snow,cost,carry,app_assoc] at ho ⊢
  have he : sumN (summands (amount m) ++ [ridge,z]) = amount (inc m) := by
    rw [show [ridge,z] = [ridge] ++ [z] by rfl,← List.append_assoc,
      show [ridge] = summands ridge from rfl,← summands_app,← amount_inc]
    rw [sumN,List.foldl_append]
    change sf (add (sumN (summands (amount (inc m)))) z) = _
    rw [Mountain.total (mult_ot _),add_z_right,sf_ot (mult_ot _)]
  have ht := Graft.fold (l := summands (amount m) ++ [ridge,z]) (t := app (weight (bare n)) a)
    (by rw [he];exact ho)
  rw [he,amount,summands_app (Canopy.total _),summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩] at ht
  simp only [List.append_assoc] at ht
  exact ht

theorem row_read (m : Count)(n : Nat) : March.Read 0 0 (rootFace m n) (snow m n) := by
  have ht := flagged (m := m) (r := 0) (n := n) (March.empty 1)
    (by rw [app_z_right];exact snow_ot _ _)
  rw [app_z_right,List.append_nil] at ht
  exact ht

def Begun (m : Count) := Result (tail (inc m)) (amount (inc m))

theorem rows (hb : Begun m) (hs : standard (rowAt m n)) : Result (rowAt m n) (snow m n) := by
  induction n with
  | zero => rw [snow_zero];exact hb
  | succ n ih =>
    have hs' := hs
    rw [row_next] at hs'
    have hv := ih (by simpa using Sibling.take (i := (rowAt m n).length) hs')
    have hr : Roots (rowAt m (n+1)) (psi z (snow m (n+1)) z) := by
      rw [row_eq] at hs ⊢;exact (row_read m (n+1)).roots hs (snow_root _ _)
    have ha : isOT (Snoc.arg (rowAt m (n+1))) = true := by
      rw [row_eq] at hs ⊢;rw [(row_read _ _).arg hs];exact snow_ot _ _
    rw [snow_step] at hr
    obtain ⟨ht,hl⟩ := carried (D := ⟨_,hs⟩) (snow_band (snow m n) 0 m n) rfl
      (Mountain.bare_bundle _).sound hv (row_next m n) hr ha
    change Tree (rowAt m (n+1)) _ at ht
    rw [← snow_step,row_eq] at ht
    refine ⟨?_,hl⟩
    rw [row_eq]
    exact read_base (row_read _ _) ht (fun _ hq => cost_mem hq)

#print axioms rows

def plain (h : Canopy.Series) (n : Nat) := unit 0 0 (start h) (bare n)
def plainArg (h : Canopy.Series) (n : Nat) := cost (start h) (bare n)

theorem plain_eq (h : Canopy.Series) (n : Nat) :
    plain h n = March.base (train 1 0 (start h) (bare n)) := by
  simp [plain,unit,March.base,train]

theorem plain_next (h : Canopy.Series) (n : Nat) : plain h (n+1) = plain h n ++ [(1,1,1)] := by
  simp [plain,unit,Mountain.bare_row,Mountain.tags,List.replicate_succ']

theorem plain_zero (h : Canopy.Series) : plain h 0 = line (start h) := by
  simp [plain,unit,line,March.base,bare,row]

theorem plain_arg (h : Canopy.Series) (n : Nat) :
    plainArg h n = app (Canopy.total h.1) (Mountain.pile n) := by
  rw [plainArg,cost,carry,amount_start,Mountain.bare_weight]

theorem plain_step (h : Canopy.Series) (n : Nat) : plainArg h (n+1) = app (plainArg h n) Lift.W := by
  rw [plain_arg,plain_arg,Mountain.pile,mulT_succ' Lift.W,app_assoc]

theorem plain_root (h : Canopy.Series) (n : Nat) : isOT (psi z (plainArg h n) z) = true := by
  rw [plain_arg]
  apply Arch.prefix_root h.2.root
  · exact Parade.term_ot n
  intro q hq
  have hn := h.2.mem hq
  cases n with
  | zero => exact z_le _
  | succ n => exact (show Lift.W ≤ threshold by decide).trans hn

theorem plain_read (h : Canopy.Series) (n : Nat) (hn : h.1 ≠ []) :
    Read 0 0 (train 1 0 (start h) (bare n)) (plainArg h n) := by
  have ho := isOT_arg (plain_root h n)
  have ht := Canopy.with_row h.2.pos hn (isOT_arg h.2.root) (March.empty 1)
    (Mountain.bare_bundle n).sound (isOT_app_right ho) 0
  rw [List.append_nil,app_z_right] at ht
  rw [plainArg,cost,carry,amount_start] at ho ⊢
  rw [train,chain,start]
  simp only [March.chain,List.append_nil]
  exact ⟨_,ht,Mountain.total ho⟩

theorem plain_bundle (h : Canopy.Series) (n : Nat) (g : T) :
    Bundle g (start h) 0 (bare n) := by
  apply bundle _ _ (isOT_arg (plain_root h n)) (.inl rfl)
  · intro p hp
    obtain rfl := (List.mem_replicate.mp hp).2
    exact Run.sky.body
  intro p hp
  obtain rfl := (List.mem_replicate.mp hp).2
  exact z_lt_psi _ _ _

def BegunAt (m : Count) := if m.pairs = 0 then Result (line m) (amount m) else
  Result (tail m) (amount m)

theorem plain_rows {h : Canopy.Series} (hn : h.1 ≠ []) (hb : BegunAt (start h)) (hs : standard (plain h n)) :
    Result (plain h n) (plainArg h n) := by
  induction n with
  | zero =>
    rw [plain_zero,plainArg,show bare 0 = [] from rfl,cost_nil];exact hb
  | succ n ih =>
    have hs' := hs
    rw [plain_next] at hs'
    have hv := ih (by simpa using Sibling.take (i := (plain h n).length) hs')
    have hr : Roots (plain h (n+1)) (psi z (plainArg h (n+1)) z) := by
      rw [plain_eq] at hs ⊢;exact (plain_read h (n+1) hn).roots hs (plain_root _ _)
    have ha : isOT (Snoc.arg (plain h (n+1))) = true := by
      rw [plain_eq] at hs ⊢;rw [(plain_read _ _ hn).arg hs];exact isOT_arg (plain_root _ _)
    rw [plain_step] at hr
    obtain ⟨ht,hl⟩ := carried (D := ⟨_,hs⟩) ((plain_bundle h n (plainArg h n)).band (.inl rfl)) rfl
      (Mountain.bare_bundle _).sound hv (plain_next h n) hr ha
    change Tree (plain h (n+1)) _ at ht
    rw [← plain_step,plain_eq] at ht
    refine ⟨?_,hl⟩
    rw [plain_eq]
    exact read_base (plain_read _ _ hn) ht (fun _ hq => cost_mem hq)

#print axioms plain_rows
end Ytosk.Inverse.Arbor

/-! # Nonempty arguments after a mixed prefix -/
namespace Ytosk.Inverse.Arbor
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

def Ready (m : Count) := BegunAt m ∧ m.blocks.1 ≠ []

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
  refine Arbor.bundle ?_ ?_ h.ordered (.inr h.first)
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
  refine ⟨_,prepend hh m.blocks,?_⟩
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

theorem seq_plain (h : Canopy.Series)(n : Nat) :
    fs (wrap (cost (start h) []) (upper one)) (natT n) = psi z (plainArg h n) z := by
  have hc : cof (app (cost (start h) []) (upper one)) = .omega := by
    rw [cof_app _ (by simp [upper])];rfl
  rw [wrap,(omega_psi _ hc _).2,fs_app _ (by simp [upper]),
    show fs (upper one) (natT n) = Mountain.pile n from fs_succ_arg wT z n,
    cost_nil,plainArg,cost,carry,Mountain.bare_weight]

theorem tagged_plain {h : Canopy.Series} (hn : h.1 ≠ []) (hb : BegunAt (start h)) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (he : D.1 = deck (start h) [] ++ box 1 0 M) (hr : Roots D.1 (wrap (cost (start h) []) (upper x)))
    (hv : expand M 1 = []) (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (wrap (cost (start h) []) (upper x)) ∧ Low.Range highM.1 D.1 := by
  have hx := Groups.successor ht hm hz
  rw [hv] at hx
  change x = one at hx
  rw [hx] at hr ⊢
  have hc : cof (wrap (cost (start h) []) (upper one)) = .omega := by
    apply (omega_psi _ _ 0).1
    rw [cof_app _ (by simp [upper])];rfl
  let H := fun P y => ∃ n, P = plain h n ∧ y = psi z (plainArg h n) z
  have hs : Solved highM.1 H D (wrap (cost (start h) []) (upper one)) := by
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
    rw [hh];exact (plain_rows hn hb (hh ▸ E.2)).1.seed.tree
  refine ⟨hs.1,extend_range hs ⟨by unfold Certified;rw [hs.1.eval];exact hs.1,ha⟩
    (Low.Range.refl _) ?_⟩
  rintro E _ _ ⟨n,hh,_⟩ _
  rw [hh];exact (plain_rows hn hb (hh ▸ E.2)).2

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
            exact tagged_plain (h:=j) hb0.2 hb0.1 ht hm hz he' hr' hv ha
          obtain ⟨k,rfl⟩ := Arbor.split hp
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
end Ytosk.Inverse.Arbor

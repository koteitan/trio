import Inverse.ArchLine

/-! # Empty markers after either kind of block -/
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
    (fun _ _ _ hg ho => Arch.range hb.1 hg ho)⟩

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
  refine ⟨_,prepend ((March.flagged h r n).extend m.pairs) m.triples,?_⟩
  rw [snow,cost,carry,app_assoc] at ho ⊢
  have he : sumN (summands (amount m) ++ [ridge,z]) = amount (inc m) := by
    rw [show [ridge,z] = [ridge] ++ [z] by rfl,← List.append_assoc,
      show [ridge] = summands ridge from rfl,← summands_app,← amount_inc]
    rw [sumN,List.foldl_append]
    change sf (add (sumN (summands (amount (inc m)))) z) = _
    rw [Mountain.total (mult_ot _),add_z_right,sf_ot (mult_ot _)]
  have ht := Graft.fold (l := summands (amount m) ++ [ridge,z]) (t := app (weight (bare n)) a)
    (by rw [he];exact ho)
  rw [he,amount,summands_app (mulT threshold _),summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩] at ht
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


def plain (h n : Nat) := unit 0 0 (start (h+1)) (bare n)
def plainArg (h n : Nat) := cost (start (h+1)) (bare n)

theorem plain_eq (h n : Nat) :
    plain h n = March.base (train 1 0 (start (h+1)) (bare n)) := by
  simp [plain,unit,March.base,train]

theorem plain_next (h n : Nat) : plain h (n+1) = plain h n ++ [(1,1,1)] := by
  simp [plain,unit,Mountain.bare_row,Mountain.tags,List.replicate_succ']

theorem plain_zero (h : Nat) : plain h 0 = line (start (h+1)) := by
  simp [plain,unit,line,March.base,bare,row]

theorem plain_arg (h n : Nat) :
    plainArg h n = app (mulT threshold (h+1)) (Mountain.pile n) := by
  rw [plainArg,cost,carry,amount_start,Mountain.bare_weight]

theorem plain_step (h n : Nat) : plainArg h (n+1) = app (plainArg h n) Lift.W := by
  rw [plain_arg,plain_arg,Mountain.pile,mulT_succ' Lift.W,app_assoc]

theorem plain_root (h n : Nat) : isOT (psi z (plainArg h n) z) = true := by
  rw [plain_arg]
  apply prefix_root (triples_root _)
  · exact Parade.term_ot n
  intro q hq
  rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq]
  cases n with
  | zero => exact z_le _
  | succ n => exact (show Lift.W ≤ threshold by decide)

theorem plain_read (h n : Nat) : Read 0 0 (train 1 0 (start (h+1)) (bare n)) (plainArg h n) := by
  have ho := isOT_arg (plain_root h n)
  have hs := (Mountain.bare_bundle n).sound
  have ht := Grove.AfterPeak.read (March.empty 1) hs (isOT_app_right ho) 0
  rw [List.append_nil,app_z_right] at ht
  rw [train,chain,start,Normal.many,List.range_succ,List.flatMap_append]
  simp only [List.flatMap_singleton,March.chain,List.append_nil,List.append_assoc]
  refine ⟨_,prepend ht h,?_⟩
  have he := Mountain.total ho
  rw [plainArg,cost,carry,amount_start,mulT_succ',app_assoc,summands_app] at he
  rw [plainArg,cost,carry,amount_start,mulT_succ',app_assoc];exact he

theorem plain_bundle (h n : Nat) (g : T) :
    Bundle g (start (h+1)) 0 (bare n) := by
  apply bundle _ _ (isOT_arg (plain_root h n)) (.inl rfl)
  · intro p hp
    obtain rfl := (List.mem_replicate.mp hp).2
    exact Run.sky.body
  intro p hp
  obtain rfl := (List.mem_replicate.mp hp).2
  exact z_lt_psi _ _ _

def BegunAt (m : Count) := if m.pairs = 0 then Result (line m) (amount m) else
  Result (tail m) (amount m)

theorem plain_rows (hb : BegunAt (start (h+1))) (hs : standard (plain h n)) :
    Result (plain h n) (plainArg h n) := by
  induction n with
  | zero =>
    rw [plain_zero,plainArg,show bare 0 = [] from rfl,cost_nil];exact hb
  | succ n ih =>
    have hs' := hs
    rw [plain_next] at hs'
    have hv := ih (by simpa using Sibling.take (i := (plain h n).length) hs')
    have hr : Roots (plain h (n+1)) (psi z (plainArg h (n+1)) z) := by
      rw [plain_eq] at hs ⊢;exact (plain_read h (n+1)).roots hs (plain_root _ _)
    have ha : isOT (Snoc.arg (plain h (n+1))) = true := by
      rw [plain_eq] at hs ⊢;rw [(plain_read _ _).arg hs];exact isOT_arg (plain_root _ _)
    rw [plain_step] at hr
    obtain ⟨ht,hl⟩ := carried (D := ⟨_,hs⟩) ((plain_bundle h n (plainArg h n)).band (.inl rfl)) rfl
      (Mountain.bare_bundle _).sound hv (plain_next h n) hr ha
    change Tree (plain h (n+1)) _ at ht
    rw [← plain_step,plain_eq] at ht
    refine ⟨?_,hl⟩
    rw [plain_eq]
    exact read_base (plain_read _ _) ht (fun _ hq => cost_mem hq)

#print axioms plain_rows
end Ytosk.Inverse.Arch


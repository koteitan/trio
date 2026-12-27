import Inverse.FanBase
import Inverse.MarchDiagonal

/-! # Successive rows after a chain at the root -/
namespace Ytosk.Inverse.Fan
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
open March (carry line tail mark peak)
variable {k n m : Nat} {D E : trio.State} {L S U V : Cargo} {P M Q : Mat} {x b y t : T}

theorem read_base (h : March.Read 0 0 M x) (ht : Tree (March.base M) (psi z x z))
    (hl : ∀ q ∈ summands x, Lift.W ≤ q) : After.Base (March.base M) x := by
  have he := h.arg ⟨ht.data.1,ht.data.2.1⟩
  refine ⟨⟨h.atomic,ht,by rw [he];exact isOT_arg ht.data.2.2.ot,?_⟩,he⟩
  rw [he]
  exact fun _ hq => (show Om one ≤ Lift.W by decide).trans (hl _ hq)

theorem rise_rep (h : Band (weight U) m 0 U V) (ho : isOT (psi z (weight U) z) = true)
    (P : Mat) (n : Nat) :
    Rep P (weight U) (P ++ March.rises 1 1 m V (n+1)) (psi z (shelf U n U) z) := by
  obtain ⟨_,hr⟩ := h.climb (r := 0) le_rfl (a := z) (d := 1) ho (by decide)
    (.root ho) (.inr rfl) n (h.run _ _ (Nat.zero_le _))
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [March.rises_end]
  exact ⟨_,_,hr.body,by simp [path,March.unit,train,Normal.block,Nat.add_comm],rfl⟩

theorem advance (h : Band (weight U) m 0 U V) (hs : Sound V)
    (hb : Result (March.unit 0 0 m V) (weight U))
    (he : D.1 = March.unit 0 0 m V ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app (weight U) Lift.W) z))
    (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (psi z (app (weight U) Lift.W) z) ∧ Low.Range highM.1 D.1 := by
  have hc : cof (app (weight U) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have ho := hb.1.seed.tree.data.2.2.ot
  have hv : Solved (March.unit 0 0 m V) (Rep (March.unit 0 0 m V) (weight U)) D
      (psi z (app (weight U) Lift.W) z) := by
    apply Scheme.solved_seq (by rw [he];simp) hr (omega_psi z hc 0).1
    · intro n
      have hh := March.expand_rises [] 0 0 m (n+2) hs
      rw [March.rises_next] at hh
      simp only [List.nil_append,Nat.zero_add] at hh
      rw [he,hh]
      refine ⟨_,rise_rep h ho _ n,h.shelf_ot (Nat.zero_le _) ho (.inr rfl),?_,?_⟩
      · rw [(omega_psi _ hc _).2,fs_app _ (by decide),fs_W]
        exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
      exact wrap_lt _ (Normal.small_node n _)
    intro E _ _ he ho
    exact (resolve hb.1 he ho).1
  exact ⟨hv.1,extend_range hv ⟨by unfold Certified;rw [hv.1.eval];exact hv.1,ha⟩ hb.2
    (fun _ _ _ hg ho => Fan.range hb.1 hg ho)⟩

theorem carried (h : Band x m 0 (load m S) V) (hx : x = cost m S) (hs : Sound V)
    (hb : Result (March.unit 0 0 m V) x)
    (he : D.1 = March.unit 0 0 m V ++ [(1,1,1)]) (hr : Roots D.1 (psi z (app x Lift.W) z))
    (ha : isOT (Snoc.arg D.1) = true) :
    Tree D.1 (psi z (app x Lift.W) z) ∧ Low.Range highM.1 D.1 := by
  rw [← load_eq] at hx
  subst x;exact advance h hs hb he hr ha

def rootFace (m n : Nat) := March.chain 1 0 (m+1) ++ (1,1,1)::row 1 0 (bare n)

def rowAt (m n : Nat) := March.unit 0 0 (m+1) (bare (n+1))
theorem row_eq (m n : Nat) : rowAt m n = March.base (rootFace m n) := by
  simp [rowAt,March.unit,March.base,rootFace,Mountain.bare_row,Mountain.tags,List.replicate_succ]

theorem row_next (m n : Nat) : rowAt m (n+1) = rowAt m n ++ [(1,1,1)] := by
  simp [rowAt,March.unit,Mountain.bare_row,Mountain.tags,List.replicate_succ']

theorem row_read (m n : Nat) : March.Read 0 0 (rootFace m n) (snow m n) := by
  have ht := March.flagged_read (k := m) (r := 0) (n := n) (March.empty 1)
    (by rw [app_z_right];exact snow_ot _ _)
  rw [app_z_right,List.append_nil] at ht
  exact ht

def Begun (m : Nat) := Result (tail m) (mulT Ramp.ridge (m+1))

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
end Ytosk.Inverse.Fan

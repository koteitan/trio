import Inverse.MarchLine
import Inverse.MarchCopies

/-! # The limit after any number of upgraded pairs -/
namespace Ytosk.Inverse.March
open T Levels Forest Graft
open Stack (Tree Roots)
open Principal (standard)
open Mountain (upper row bare weight)
open Ramp (ridge prior)
open Port (core)
open Locate (Readable Line roundTrip)
variable {n k i j d r : Nat} {x y a b : T} {M N : Mat}

open Mountain (Mass reset)
open Normal (feed omega_psi omega_ot)
open Deep (Reading)
def peak (k r : Nat) := carry k (prior r)

theorem peak_ot (k r : Nat) : isOT (peak k r) = true := isOT_arg (prior_ot _ _)

theorem peak_node (k r s : Nat) : isOT (node r (peak k s)) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,peak_ot _ _,rfl,z_le _,fun _ hq =>
    comps_lt (prior_ot _ _) _ (comps_mono (z_le _) hq)⟩

theorem mass (k r : Nat) : Mass (peak k r) := by
  refine ⟨peak_ot _ _,?_,?_⟩
  · cases k with
    | zero => exact (Ramp.prior_mass r).ge
    | succ k => rw [peak,carry_next];exact (Mountain.upper_ge _).trans (le_app_self _ _)
  intro q hq
  rw [peak,carry,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact Mountain.upper_ge _
  exact (Ramp.prior_mass _).mem _ hq

theorem peak_mono (k : Nat) : StrictMono (peak k) := fun _ _ hh =>
  (app_lt_app_left_iff _).mpr (Nested.upper_mono (psi_lt_psi_z_iff.mpr (.inl (Strip.mono
    (show _+1 < _+1 from Nat.succ_lt_succ hh)))))

theorem ordered (k j r s : Nat) : isOT (app (peak k j) (node r (peak k s))) = true :=
  isOT_app_of (peak_ot _ _) (peak_node _ _ _) (fun _ hq =>
    (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))

theorem merge (k j r s : Nat) (ha : isOT a = true) (hr : a < idx r) (hl : j < s)
    (ho : isOT (psi a (peak k j) z) = true) :
    sf (psi a (app (peak k j) (node r (peak k s))) z) = psi a (peak k s) z := by
  have he : spArg a z (peak k j) = peak k j := by
    have h := sf_psi_spArg ha (peak_ot k j)
    exact (psi.inj (h.symm.trans (sf_ot ho))).2.1
  rw [sf_psi_spArg ha (ordered _ _ _ _),spArg_app,he]
  change psi a (feed a (peak k j) r (peak k s)) z = _
  rw [reset hr (peak_mono k hl),Ramp.high_feed (Ramp.mass_high (mass _ _) _) hr (peak_node _ _ _)]

theorem read (d r k n : Nat) :
    Reading d (rises d (r+1) (k+1) [] (n+1)) (node r (peak k (r+1+n))) := by
  induction n generalizing d r with
  | zero =>
    have h := (run_read (r := r+1) (k := k) (empty (d+1)) (by simpa using peak_ot k (r+1))).cons
      (c := peak k (r+1)) (empty d) (by rw [app_z_right];exact sf_ot (peak_node _ _ _))
      (by simpa using peak_node k r (r+1))
    simpa [rises,unit,row,Normal.block] using h
  | succ n ih =>
    have h := (run_read (r := r+1) (k := k) (ih (d+1) (r+1)) (ordered _ _ _ _)).cons
      (c := peak k (r+1+1+n)) (empty d)
      (merge _ _ _ _ (isOT_natT _) (Strip.mono (by omega : r+1 < r+1+1)) (by omega)
        (peak_node _ _ _)) (by simpa using peak_node k r (r+1+1+n))
    rw [rises_next,show r+1+n.succ = r+1+1+n by omega]
    simpa [unit,row,Normal.block] using h

theorem expand_tail (k n : Nat) :
    expand (tail k) (n+1) = line (k+1) ++ rises 1 1 (k+1) [] n := by
  have he := expand_rises [] 0 0 (k+1) (n+1) (L := []) (by simp [Groups.Sound])
  rw [rises_next] at he
  simpa [tail,line,base,unit,row] using he

theorem tail_data (k n : Nat) :
    Roots (expand (tail k) (n+2)) (psi z (peak k (n+1)) z) := by
  have hs : standard (expand (tail k) (n+2)) := ⟨.exp _ (before k).1,expand_ne_SRO (before k).1 _⟩
  rw [expand_tail] at hs ⊢
  have h : Reading 1 (rises 1 1 (k+1) [] (n+1)) (node 0 (peak k (n+1))) := by
    simpa [Nat.add_comm] using read 1 0 k n
  have hr := run_read (r := 0) (k := k) h (ordered _ _ _ _)
  have he := Snoc.root_formula hr.atomic hs.1 hs.2 (by rw [hr.arg hs];exact ordered _ _ _ _)
  have hm := merge k 0 0 (n+1) (a := z) rfl (by decide) (by omega) (prior_ot _ _)
  rw [sf_psi_spArg (show isOT z = true by rfl) (ordered _ _ _ _)] at hm
  rw [hr.arg hs] at he
  have hv : (valuation (line (k+1) ++ rises 1 1 (k+1) [] (n+1))).o 0 =
      psi z (peak k (n+1)) z := he.trans hm
  rw [← hv]
  exact Forest.atom (consistent hs.1 hs.2) hr.atomic hs.1 hs.2 (by rw [hv];exact prior_ot _ _)


theorem mark_limit (k : Nat) : cof (mark k) = .omega := by
  rw [mark,mulT_succ']
  exact (omega_psi _ (by rw [cof_app _ (show ridge ≠ z by decide)];rfl) 0).1

theorem seq (k n : Nat) : fs (mark k) (natT (n+1)) = psi z (peak k n) z := by
  rw [mark,mulT_succ',
    (omega_psi z (show cof (app (mulT ridge k) ridge) = .omega by
      rw [cof_app _ (show ridge ≠ z by decide)];rfl) _).2,fs_app _ (show ridge ≠ z by decide)]
  change psi z (app (mulT ridge k) (fs (upper Lift.W) (natT (n+1)))) z = _
  rw [upper,(omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl

theorem tail_eval (k n : Nat) :
    evaluate (expand (tail k) (n+1)) = fs (evaluate (tail k)) (natT (n+1)) := by
  rw [eval_tail,seq]
  cases n with
  | zero =>
    rw [expand_tail,show rises 1 1 (k+1) [] 0 = [] from rfl,List.append_nil]
    exact eval_line k
  | succ n => exact (tail_data k n).value (.exp _ (before _).1) (expand_ne_SRO (before _).1 _)

theorem tail_bounds (k : Nat) : Remaining.At (tail k) := by
  refine ⟨by rw [eval_tail];exact mult_root _, fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [tail_eval,eval_tail]
  exact ⟨(Nested.increasing (mark_limit k) (by omega : n < n+2)).le,
    (omega_ot (mult_root _) (mark_limit k) _).2⟩

#print axioms tail_eval
#print axioms tail_bounds
end Ytosk.Inverse.March

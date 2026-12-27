import Inverse.Pier
/-! # The interval up to (110)(221)(310) at any suitable prefix -/
namespace Ytosk.Inverse.Pier
open T Levels Forest Mountain Relation Graft
open Groups (liftBy lift_shift Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open BMRank (rank)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

open Normal (feed)

theorem represent (h : Start P b) (ht : Tree M x) (ho : isOT (val b x) = true) :
    Rep P b (Badge.base P ++ liftBy 3 M) (val b x) := by
  have hl : upper x ≤ b :=
    (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,val_lt_Om1 (Tower.val ht)⟩) : upper x < endArg).le.trans h.large
  have hb : b ≠ z := ((show z < endArg by decide).trans_le h.large).ne'
  have hw : isOT (app b (node 0 (upper x))) = true := isOT_arg ho
  have he : feed z b 0 (upper x) = app b (node 0 (upper x)) :=
    step_append (isOT_app_right hw) hw (fun hv => (hl.not_gt hv).elim)
  have hf : Link z b b 0 (upper x) := ⟨fun h => (hb h).elim,.inl
    ⟨isOT_app_right hw,by rw [he];exact ho,hw,hw,fun _ h => (hl.not_gt h).elim,fun h => (hb h).elim⟩⟩
  have hu : Run b (idx 0) 2 (box 2 1 M) (upper x) (upper x) := add_box Bundle.nil ht 2 0 (upper_ot ht)
  have hg := Run.attach (.root h.seed.tree.data.2.2.ot) hu hf
  rw [he] at hg
  refine ⟨_,_,hg.body,?_,rfl⟩
  simp [Badge.base,Badge.pair,Badge.marked,box]

def arg (b : T) := app b (node 0 endArg)

def tower (b : T) : Nat → T
  | 0 => z
  | n+1 => val b (tower b n)

theorem fs_ceiling (b : T) (n : Nat) : fs (ceiling b) (natT n) = tower b (n+1) := by
  have hn : arg b ≠ z := fun he => (show node 0 endArg ≠ z by decide) (app_eq_z he).2
  have hc : cof (arg b) = .big z := by
    rw [arg,cof_app _ (by decide : node 0 endArg ≠ z)];rfl
  have he (x : T) : fs (arg b) x = app b (node 0 (upper x)) := by
    rw [arg,fs_app _ (by decide : node 0 endArg ≠ z)];rfl
  have hg : gam z (arg b) n = tower b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih];rfl
  change fs (psi z (arg b) z) _ = _
  rw [fs_psi_diag hn hc (by decide),hg,he];rfl

theorem cof_ceiling (b : T) : cof (ceiling b) = .omega := by
  have hn : arg b ≠ z := fun he => (show node 0 endArg ≠ z by decide) (app_eq_z he).2
  have hc : cof (arg b) = .big z := by
    rw [arg,cof_app _ (by decide : node 0 endArg ≠ z)];rfl
  have hh : isSucc (arg b) = false := not_succ_of_cof_big hc
  change cof (psi z (arg b) z) = _
  rw [cof,if_neg hn,if_neg (by rw [hh]; decide),hc];rfl

section
variable (h : Start P b) (hs : standard (limit P))
include h hs

theorem last_parent : par (cap (Badge.base P) 3) 1 (Badge.base P).length = some 0 := by
  rw [Badge.len];exact (parents h.seed.atomic hs).2.2.2.2.2

theorem step (n : Nat) :
    expand (limit P) (n+1) = Badge.base P ++ liftBy 3 (expand (limit P) n) :=
  cap_step (last_parent h hs) hs n

theorem child (n : Nat) : Tree (expand (limit P) n) (tower b n) := by
  induction n with
  | zero =>
    change Tree (expand (cap (Badge.base P) 3) 0) _
    rw [expand_cap (last_parent h hs) hs];exact Normal.empty_tree
  | succ n ih =>
    have hr : standard (expand (limit P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    have ho := (omega_ot h.ot (cof_ceiling b) n).1
    rw [fs_ceiling] at ho
    exact (Mountain.resolve (D := ⟨_,hr⟩) h.toBase (by
      change Rep _ _ (expand (limit P) (n+1)) _
      rw [step h hs]; exact represent h ih ho) ho).1

theorem tree : Tree (limit P) (ceiling b) := by
  refine .node (tower b) hs.1 hs.2 (data h hs).1 (fun n _ => child h hs n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n => rw [← fs_ceiling];exact (omega_ot h.ot (cof_ceiling b) _).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ h.ot (cof_ceiling b) _ hy hl
  rw [fs_ceiling] at he
  exact ⟨n+1,he.le⟩

theorem ready : Snoc.Ready (limit P) := by
  refine ⟨by unfold Certified;rw [(tree h hs).eval];exact tree h hs,?_⟩
  rw [(data h hs).2];exact isOT_arg h.ot

theorem full_range : Low.Range P (limit P) := by
  intro E hc hp he
  let D : trio.State := ⟨_,hs⟩
  rcases (Criterion.lex_le (A := E) (B := D) he).eq_or_lt with hh|hh
  · rw [Common.injective hh];exact ready h hs
  rw [BMRank.eqn D (by change limit P ≠ [];rw [form];simp [tailM]),Ordinal.lt_iSup_iff] at hh
  obtain ⟨n,hg⟩ := hh
  have ho := (omega_ot h.ot (cof_ceiling b) n).1
  rw [fs_ceiling] at ho
  have hx : Rep P b (trio.step D (n+1)).1 (tower b (n+1)) := by
    change Rep _ _ (expand (limit P) (n+1)) _
    rw [step h hs];exact represent h (child h hs n) ho
  exact Mountain.range h.toBase hx ho E hc hp (Criterion.not_lex ((Order.lt_succ_iff.mp hg).trans
    (BMRank.le (expansion_reach D (Nat.le_succ n)))))
end

#print axioms tree
#print axioms full_range
end Ytosk.Inverse.Pier

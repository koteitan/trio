import Inverse.VaultLadder

/-! # A chain of successor subscripts telescopes to the final subscript -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


def base (v : T) := init (add v wT)
def offset (v : T) := count v - count (base v)
def top (v : T) := psi v (Om (app (base v) wT)) z

theorem suffix (hv : app (base v) (natT (offset v)) = v) (n : Nat) :
    app (base v) (natT (offset v+n)) = app v (natT n) := by
  have he (i : Nat) : natT (i+n) = app (natT i) (natT n) := by
    induction i with
    | zero => simp [natT]
    | succ i ih => rw [Nat.succ_add,natT,ih];rfl
  rw [he,← app_assoc,hv]

theorem seq (hv : app (base v) (natT (offset v)) = v) (n : Nat) : cof (top v) = .omega ∧
    fs (top v) (natT (offset v+n)) = psi v (Om (app v (natT n))) z := by
  have hc : cof (app (base v) wT) = .omega := (cof_app (base v) (by decide : wT ≠ z))
  have hn : app (base v) wT ≠ z := fun h => (by have := (app_eq_z h).2;contradiction)
  have hs : isSucc (app (base v) wT) = false := isSucc_app (base v) (by decide : wT ≠ z)
  have hu : cof (Om (app (base v) wT)) = .omega := by simp [Om,cof,hn,hs,hc]
  have hf : fs wT (natT (offset v+n)) = natT (offset v+n) := (psi.inj (Mountain.fs_W (offset v+n))).1
  rw [top,(Normal.omega_psi v hu (offset v+n)).2]
  refine ⟨(Normal.omega_psi v hu (offset v+n)).1,?_⟩
  simp [Om,fs,hn,hs,fs_app _ (by decide : wT ≠ z),hf,suffix hv]

theorem next (v : T) (i : Nat) : app v (natT (i+1)) = succ (app v (natT i)) := by
  rw [show natT (i+1) = succ (natT i) from Normal.idx_succ i,succ,succ,app_assoc]

theorem ot (hv : app (base v) (natT (offset v)) = v) (ho : isOT (top v) = true) (i n : Nat) :
    isOT (psi (app v (natT i)) (Om (app v (natT n))) z) = true := by
  have ht (m : Nat) : isOT (psi v (Om (app v (natT m))) z) = true := by
    rw [← (seq hv m).2]
    exact (Normal.omega_ot ho (seq hv m).1 _).1
  exact isOT_psi_iff.mpr ⟨isOT_om.mp (isOT_arg (ht i)),isOT_arg (ht n),rfl,z_le _,fun _ h =>
    comps_lt (ht n) _ (comps_mono (le_app_self _ _) h)⟩

theorem absorb (ha : isOT a = true) (h : isOT (psi s (Om t) z) = true) (hs : a < s) (ht : s < t) :
    sf (psi a (psi s (Om t) z) z) = psi a (Om t) z := by
  rw [sf_psi_spArg ha h]
  change psi a (step a z s (Om t) z) z = _
  rw [step,if_pos ⟨T.z_lt_psi ..,psi_lt_psi_z_iff.mpr (.inl hs)⟩,H_eq h]
  have hh : ¬ lt (Om t) (Om (succ s)) = true := (succ_le_of_lt ht).not_gt ∘ om_lt_om.mp
  unfold Om at hh ⊢
  rw [split,if_neg hh,split,if_pos rfl,app_z_right]

namespace Run
variable (h : Run N r d e (n+2)) (hc : Cons N ρ) (hh : app (base (ρ.v r)) (natT (offset (ρ.v r))) = ρ.v r)
    (ho : isOT (top (ρ.v r)) = true)
include h hc hh ho

theorem sub (hi : i ≤ n+1) : ρ.v (r+i) = app (ρ.v r) (natT i) := by
  induction i with
  | zero => simp [natT]
  | succ i ih =>
    have he := h.item (i+1) (by omega)
    have hn : entry N 1 (r+(i+1)) ≠ 0 := by rw [e1_of_col he];omega
    have hp := h.parent (by omega : i+1 < n+2)
    rw [(hc _ (by have := h.len;omega : r+(i+1) < N.length)).2,vRhs,if_neg hn,
      e2_of_col he,if_pos rfl,Nat.add_succ,hp.2,h.none (by omega : i+1 < n+2)]
    change sf (add (ρ.v (r+i)) one) = _
    have ht := isOT_sub (ot hh ho i 0)
    rw [ih (by omega),add_one_eq_succ ht,sf_ot (isOT_succ ht),next]

theorem node (hi : i ≤ n) :
    ρ.o (r+i) = psi (app (ρ.v r) (natT i)) (Om (app (ρ.v r) (natT (n+1)))) z := by
  suffices ∀ j i, n-i ≤ j → i ≤ n →
      ρ.o (r+i) = psi (app (ρ.v r) (natT i)) (Om (app (ρ.v r) (natT (n+1)))) z from
    this _ i le_rfl hi
  intro j
  induction j with
  | zero =>
    intro i hj hi
    have he : i = n := by omega
    subst i
    have hl : r+n+1+1 = N.length := by rw [h.len];omega
    have hy := h.item (n+1) (by omega)
    have hv := ot hh ho n (n+1)
    have ht := isOT_arg hv
    have he' : ρ.o (r+n+1) = Om (app (ρ.v r) (natT (n+1))) := by
      rw [(hc _ (by omega : r+n+1 < N.length)).1,oRhs,children_last hl,Nat.add_assoc r n 1,
        h.sub hc hh ho (le_refl (n+1))]
      exact sf_ot ht
    rw [(hc _ (by omega : r+n < N.length)).1,oRhs,h.children_eq (by omega),
      List.map_singleton,Nat.add_assoc r _ 1,Lift.clean (e2_of_col hy),← Nat.add_assoc r n 1,he',h.sub hc hh ho (by omega),sumN_single ht]
    exact sf_ot hv
  | succ j ih =>
    intro i hj hi
    rcases hi.eq_or_lt with rfl|hi'
    · exact ih i (by omega) le_rfl
    have ht := ot hh ho (i+1) (n+1)
    have hy := h.item (i+1) (by omega)
    rw [(hc _ (by have := h.len;omega : r+i < N.length)).1,oRhs,h.children_eq (by omega),
      List.map_singleton,Nat.add_assoc r _ 1,Lift.clean (e2_of_col hy),ih (i+1) (by omega) (by omega),
      h.sub hc hh ho (by omega),sumN_single ht]
    apply absorb (isOT_sub (ot hh ho i 0)) ht
    · rw [next];exact lt_succ_self _
    exact app_lt_app_left _ (Strip.mono (by omega : i+1 < n+1))

#print axioms node
end Run
#print axioms ot
#print axioms absorb
end Ytosk.Inverse.Ladder

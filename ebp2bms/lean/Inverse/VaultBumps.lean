import Inverse.VaultFlatTest

/-! # Horizontal copies counted in the subscript of their parent -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Bumps
open Socket.Path (quiet spine safe)


def limit := psi z wT z
def top (b : T) := Om (app b limit)
def prefixOf (v : T) := (split v limit).1

theorem seq (b : T) (n : Nat) :
    cof (top b) = .omega ∧ fs (top b) (natT n) = Om (app b (psi z (natT n) z)) := by
  have hc : cof (app b limit) = .omega := cof_app b (by decide : limit ≠ z)
  have hn : app b limit ≠ z := fun h => (by have := (app_eq_z h).2;contradiction)
  have hs : isSucc (app b limit) = false := isSucc_app b (by decide : limit ≠ z)
  have hw : cof wT = .omega := rfl
  have hf : fs wT (natT n) = natT n := (psi.inj (Mountain.fs_W n)).1
  have hh : fs limit (natT n) = psi z (natT n) z := by
    rw [limit,(Normal.omega_psi z hw _).2,hf]
  simp [top,Om,cof,hn,hs,hc,fs,fs_app _ (by decide : limit ≠ z),hh]

theorem value (hv : isOT (top (prefixOf v)) = true)
    (hd : head (split v limit).2 < psi z (natT 3) z) (hn : 2 ≤ n) :
    sf (add v (omega (natT (n+1)))) = app (prefixOf v) (psi z (natT (n+1)) z) := by
  obtain ⟨hc,hf⟩ := seq (prefixOf v) (n+1)
  have he := (Normal.omega_ot hv hc (n+1)).1
  rw [hf] at he
  have hu : natT (n+1) < wT := by
    exact (om_lt_om.mp (Normal.small_node n z))
  have hω : omega (natT (n+1)) = psi z (natT (n+1)) z := by
    rw [Ytosk.omega.eq_def,if_pos (show lt (natT (n+1)) (psi z (psi one z z) z) = true from hu.trans (by decide : wT < psi z (psi one z z) z))]
  have ha : add v (psi z (natT (n+1)) z) = app (prefixOf v) (psi z (natT (n+1)) z) := by
    have h₀ : psi z (natT (n+1)) z < limit := psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hu⟩)
    have hh := add_app_drop (s:=z) (y:=natT (n+1)) (B:=prefixOf v) (lo:=(split v limit).2)
      (fun q hq => fun hl => split_fst_ge limit v _ hq (hl.trans h₀))
      (.inr (hd.trans_le (le_psi_arg (Strip.mono.monotone (by omega : 3 ≤ n+1)))))
    unfold prefixOf at hh
    rw [split_app] at hh
    exact hh
  rw [hω,ha,sf_ot (isOT_om.mp he)]

theorem compute (hv : isOT (top (prefixOf v)) = true)
    (hd : head (split v limit).2 < psi z (natT 3) z) (hn : 2 ≤ n) :
    sf (psi (sf (add v (omega (natT (n+1))))) z z) =
      fs (top (prefixOf v)) (natT (n+1)) := by
  obtain ⟨hc,hf⟩ := seq (prefixOf v) (n+1)
  have he := (Normal.omega_ot hv hc (n+1)).1
  rw [hf] at he ⊢
  rw [value hv hd hn]
  exact sf_ot he

def steady (M : Mat) (π : Nat → Bool) (g : Nat) :=
  (List.range g).all fun i =>
    safe M π i && (π i || quiet π (children M i)) &&
      (match upg M i with | none => true | some j => decide (j < g))

theorem support {flag : Bool} (ht : steady M π g = true)
    (hm : ∀ i, g ≤ i → i < M.length → π i = true) (hg : g ≤ p)
    (h : DepX M p flag i) (hi : i < M.length) :
    (i < g → flag = true) ∧ (flag = true → π i = true) := by
  induction h with
  | leaf => exact ⟨fun _ => rfl,fun _ => hm _ hg hi⟩
  | @ochild i _ hc _ _ _ ih =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    rcases lt_or_ge i g with hl|hl
    · have hh := List.all_eq_true.mp ht _ (List.mem_range.mpr hl)
      simp only [Bool.and_eq_true,Bool.or_eq_true] at hh
      apply hh.1.2.resolve_right
      intro he
      have hx := List.all_eq_true.mp he _ hc
      simp [(ih (mem_children hc).2).2 rfl] at hx
    exact hm _ hl hi
  | ov _ ih => exact ⟨fun _ => rfl,fun _ => hm _ (le_of_not_gt fun h => Bool.false_ne_true ((ih hi).1 h)) hi⟩
  | vpar _ he _ ih =>
    have ha := par_lt _ _ _ _ he
    exact ⟨fun hl => (ih (ha.trans hi)).1 (ha.trans hl),by simp⟩
  | vupg _ _ he _ ih =>
    refine ⟨fun hl => (ih (upg_lt hi he)).1 ?_,by simp⟩
    have hh := List.all_eq_true.mp ht _ (List.mem_range.mpr hl)
    simp only [he,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2
  | vbump _ _ hj hb hk _ ih =>
    refine ⟨fun hl => ?_,by simp⟩
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp ht _ (List.mem_range.mpr hl))).1).1
    have hx := List.all_eq_true.mp hh _ hj
    simp only [hb,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at hx
    have hz := List.all_eq_true.mp hx _ hk
    simp [(ih (mem_children hk).2).2 rfl] at hz

#print axioms compute
#print axioms support

end Bumps
end Ytosk.Inverse.Horizontal

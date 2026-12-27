import Inverse.VaultSocketSplit

/-! # A finite test for transporting the argument of a psi node through normalization -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Path
variable {a b c s u v t w : T} {π : Nat → Bool}

def rewrite (s a b t : T) : T → Bool
  | psi u v z =>
    let w := psi (succ u) z z
    lt b v && lt (Om a) (psi u v z) && lt b (fs v s) &&
      decide (t = spArg a b (psi u v z)) &&
      (decide ((split v w).2 ≠ z) || (solid v && decide ((split (fs v s) w).2 = z)))
  | _ => false

def test (s a b c t : T) : Bool :=
  decide (cof c = .big z) && isOT (app b c) &&
    (decide (t = app (spArg a z b) c) || rewrite s a (spArg a z b) t c)

theorem valid_fs (hc : cof c = .big z) (hx : isOT x = true) (hl : x < Om one) :
    Valid c x := ⟨hx,by rw [hc];exact hl⟩

theorem normalize (h : rewrite s a b t c = true) (hc : cof c = .big z) (ho : isOT c = true)
    (hx : isOT x = true) (hl : x < Om one) (hz : z < x) (hs : s ≤ x) :
    fs t x = spArg a b (fs c x) := by
  unfold rewrite at h
  split at h
  · rename_i u v
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hb,ha⟩,hfs⟩,ht⟩,h⟩ := h
    rw [ht]
    have hv : v ≠ z := (lt_of_le_of_lt (z_le _) (show b < v from hb)).ne'
    have hu := (cof_psi_inv hv hc).1
    have hm : b < fs v x := (show b < fs v s from hfs).trans_le (fs_le_of_le hu hs)
    rcases h with hlo|⟨hf,hs'⟩
    · exact spArg_fs_arg_trig ho hc hx hl ⟨hb,ha⟩ hlo (low hu hlo hz) hm
    by_cases he' : (split v (psi (succ u) z z)).2 = z
    · exact spArg_fs_arg_trig0 ho hc hx hl ⟨hb,ha⟩ he' (high hu hf hs' hs) hm
    exact spArg_fs_arg_trig ho hc hx hl ⟨hb,ha⟩ he' (low hu he' hz) hm
  contradiction

theorem transport (h : test s a b c t = true)
    (hx : isOT x = true) (hl : x < Om one) (hz : z < x) (hs : s ≤ x)
    (hot : isOT (psi a (fs t x) z) = true) :
    sf (psi a (sf (add b (fs c x))) z) = psi a (fs t x) z := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,ho⟩,h⟩ := h
  have hn : c ≠ z := by rintro rfl;contradiction
  have ht : isOT (app b (fs c x)) = true := by
    rw [← fs_app _ hn]
    exact (fs_ot_lt ho (valid_fs ((cof_app b hn).trans hc) hx hl)).1
  rw [add_eq_app ht,sf_ot ht,sf,sf_ot (isOT_sub hot),sf_ot ht,sf,add_z_right,
    sp_eq_spArg,spArg_app]
  rcases h with rfl|h
  · rw [fs_app _ hn] at hot ⊢
    rw [← sp_eq_spArg,sp_fold _ _ hot]
  rw [normalize h hc (isOT_app_right ho) hx hl hz hs]

#print axioms transport
end Path
end Ytosk.Inverse.Socket


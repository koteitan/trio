import Inverse.VaultSeedCut

/-! # Two principal terms whose indices or arguments vary together -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {V G X Y B C D : T}

def PairOT (V G X Y : T) :=
  isOT X = true ∧ isOT Y = true ∧ sh V (level V G) X = X ∧
  ∃ s t x y, X = psi s x z ∧ Y = psi t y z ∧ V < t ∧
    ((x = z ∧ y = z ∧ Route V G X Y) ∨
     (s = t ∧ shf V (level V G) s = s ∧ ∃ D, D ≤ s ∧ Tail V G D x y))

structure Basis (V G : T) : Prop where
  root : isOT V = true
  expOT : isOT G = true
  small : V < level V G
  limit : ¬ V < lev (omega G)

theorem Basis.ot (h : Basis V G) : isOT (level V G) = true := isOT_add h.root (isOT_omega h.expOT)

theorem PairOT.route (h : PairOT V G X Y) : Route V G X Y := by
  obtain ⟨_,_,_,s,t,x,y,rfl,rfl,ht,hh⟩ := h
  rcases hh with hh|⟨rfl,hf,D,_,ha⟩
  · exact hh.2.2
  exact .arg ht hf ha.1

theorem PairOT.plus (h : PairOT V G X Y) (hb : Basis V G)
    (ho : isOT B = true) (hf : sh V (level V G) B = B) :
    Tail V G z (add B X) (add B Y) ∧ V < lev (add B Y) := by
  have hr := h.route
  have hfix : sh V (level V G) (add B X) = add B X := by
    rw [sh_add hb.root hb.ot hb.small ho h.1,hf,h.2.2.1]
  have hot := isOT_add ho h.2.1
  obtain ⟨_,_,_,s,t,x,y,rfl,rfl,ht,hh⟩ := h
  obtain ⟨C,hc,hc'⟩ := hr.cut hb.root hb.expOT hb.limit ho hf
  rw [hc] at hfix
  rw [hc'] at hot
  rw [hc,hc']
  refine ⟨⟨prepend hr hfix,C,s,t,x,y,rfl,rfl,?_⟩,?_⟩
  · rcases hh with ⟨rfl,rfl,_⟩|hh
    · right;right
      have hlt : psi t z z < psi s z z := (hr.bounds hb.root hb.expOT hb.limit 0).2
      have hts := (psi_lt_psi_z_iff.mp hlt).resolve_right (fun h => T.not_lt_z _ h.2)
      intro a ha ho' he
      exact ⟨fun h => lt_of_not_ge fun h' => hr.no_fixed hb.root hb.expOT (isOT_psi_zz ho')
        (by rw [sh_psi_gt ha,he,sh_z]) (le_psi_sub h') (psi_lt_psi_z_iff.mpr (.inl h)),
        fun h => h.trans hts⟩
    exact .inl hh.1
  cases C with
  | z => exact ht
  | psi a b c =>
    have hm := head_le_of_app hot (by simp)
    exact ht.trans_le (lev_le_of_le hm)

#print axioms PairOT.plus

end Indirect
end Ytosk.Inverse.ThirdRow


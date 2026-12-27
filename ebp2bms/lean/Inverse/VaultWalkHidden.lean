import Inverse.VaultWalkStrict

/-! # A component lost when its observation level is raised -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

def Hidden (a s b : T) : T → Prop
  | z => False
  | psi w y c => (a ≤ w ∧ w < s ∧ b ≤ y) ∨
    (a ≤ w ∧ (Hidden a s b w ∨ Hidden a s b y)) ∨ Hidden a s b c

theorem hidden_of (hb : b ≤ x) : ∀ {t}, isOT t = true → x ∈ comps a t →
    x ∉ comps s t → Hidden a s b t
  | z,_,hx,_ => by contradiction
  | psi w y c,ho,hx,hn => by
    rw [comps] at hx hn
    rw [Hidden]
    rcases List.mem_append.mp hx with hx|hx
    · have haw : a ≤ w := le_of_not_gt (fun hl => by
        rw [if_pos (show lt w a = true from hl)] at hx;contradiction)
      rw [if_neg (show ¬ lt w a = true from haw.not_gt)] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · left
        refine ⟨haw,lt_of_not_ge fun hl => ?_,hb⟩
        rw [if_neg (show ¬ lt w s = true from hl.not_gt)] at hn
        exact hn (by simp)
      rcases lt_or_ge w s with hw|hw
      · by_cases hy : b ≤ y
        · exact .inl ⟨haw,hw,hy⟩
        right;left;refine ⟨haw,?_⟩
        rcases List.mem_append.mp hx with hx|hx
        · exact .inr (hidden_of hb (isOT_arg ho) hx (fun hh =>
            hy (hb.trans (comps_lt ho _ (comps_mono hw.le hh)).le)))
        exact .inl (hidden_of hb (isOT_sub ho) hx (by
          rw [comps_nil_of_le (isOT_sub ho) hw.le];simp))
      right;left
      refine ⟨haw,?_⟩
      rw [if_neg (show ¬ lt w s = true from hw.not_gt)] at hn
      rcases List.mem_append.mp hx with hx|hx
      · exact .inr (hidden_of hb (isOT_arg ho) hx (fun he => hn (by simp [he])))
      exact .inl (hidden_of hb (isOT_sub ho) hx (fun he => hn (by simp [he])))
    exact .inr (.inr (hidden_of hb (isOT_rest ho) hx (fun he => hn (List.mem_append_right _ he))))

#print axioms hidden_of
end Walk
end Ytosk.Inverse.Extension


import Inverse.VaultSeedEarlier

/-! # Expose the two powers at the final bump and its final child -/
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

def bumpCalc (s B C x : T) := add s (omega (add B (omega (add C x))))

theorem calc_bump {J R K : List Nat} (hc : Cons M ρ) (hg : Good3 M ρ)
    (hp : par M 1 i = some m) (h₂ : entry M 2 i ≠ 0)
    (hch : children M i = J ++ j :: R) (hb : col M j = bump M i)
    (hR : ∀ e ∈ R, col M e ≠ bump M i) (hk : children M j = K ++ [k]) :
    ρ.v i = bumpCalc (ρ.v m) (sumN (one :: J.map (bumpTerm M ρ i)))
      (sumN (K.map ρ.o)) (ρ.o k) := by
  have hj : j ∈ children M i := by simp [hch]
  have hi := (mem_children hj).1.trans (mem_children hj).2
  have h₁ : entry M 1 i ≠ 0 := by have := par1_entry_lt hp;omega
  let F := bumpTerm M ρ i
  have hot (l : List Nat) : ∀ t ∈ one :: l.map F, isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm hg _ _
  have he : sumN (one :: (children M i).map F) = add (sumN (one :: J.map F)) (F j) := by
    rw [hch,List.map_append,List.map_cons,← List.cons_append,List.append_cons,sumN_append_zeros,
      sumN_snoc,sf_ot (isOT_add (isOT_sumN _ (hot J)) (isOT_bumpTerm hg i j))]
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact hot J _ h
      rw [List.mem_singleton.mp h];exact isOT_bumpTerm hg _ _
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact if_neg (hR _ he)
  have ho : ∀ t ∈ K.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact hg.ot_o _ (mem_children (show e ∈ children M j by simp [hk,he])).2
  have hko := hg.ot_o _ (mem_children (show k ∈ children M j by simp [hk])).2
  have he' : F j = omega (add (sumN (K.map ρ.o)) (ρ.o k)) := by
    rw [show F j = _ from if_pos hb,hk,List.map_append,List.map_singleton,sumN_snoc,
      sf_ot (isOT_add (isOT_sumN _ ho) hko)]
  rw [(hc _ hi).2,vRhs,if_neg h₁,if_neg h₂,sf_ot (isOT_add (vOpt_ot hg hi)
    (isOT_omega (isOT_sumN _ (hot (children M i))))),hp,he,he']
  rfl

#print axioms calc_bump

end Indirect
end Ytosk.Inverse.ThirdRow


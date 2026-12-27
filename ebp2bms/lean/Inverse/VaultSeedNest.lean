import Inverse.VaultSeedEnd

/-! # The two accumulators above a final low upgrade -/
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

theorem nest {A K C : List Nat} (hs : standard M) (hg : Good3 M (valuation M))
    (ha : CL M r = A ++ d::K) (hc : CL M d = C ++ [e])
    (he : topped M e = true) (hl : (valuation M).v e ≤ (valuation M).v d)
    (hv : (valuation M).v r < (valuation M).v d) :
    let ρ := valuation M
    let B := t2B (ρ.v r) ρ A
    let U := t2B (ρ.v d) ρ C
    t2B (ρ.v r) ρ (A ++ [d]) = app (base B U (ρ.v d))
      (psi (ρ.v d) (app U (psi (ρ.v e) z z)) z) := by
  have hm : d ∈ CL M r := by simp [ha]
  obtain ⟨hi,hd⟩ := mem_children (cl_mem_children hm)
  have hC := consistent hs.1 hs.2
  have ho := o_cl_eq hC hg hd
  change (valuation M).o d = psi _ (t2B _ _ _) z at ho
  rw [hc,append_leaf hs hg he hc] at ho
  have hot := hg.ot_o _ hd
  rw [ho] at hot
  obtain ⟨hj,hk⟩ := cl_vals hC hg (hi.trans hd)
  rw [show CL M r = (A ++ [d]) ++ K by simp [ha],List.map_append] at hj hk
  obtain ⟨hh,hu⟩ := append_step (v:=(valuation M).v r) (ρ:=valuation M)
    (fun e h => hj _ (List.mem_append_left _ (List.mem_map_of_mem h))) (List.pairwise_append.mp hk).1 ho
  exact hh.trans (normalize hv hl hot hu)

theorem Fork.nest_route {A C : List Nat} (h : Fork M P p r q) (hg : Good3 M (valuation M))
    (gg : Good3 P (valuation P))
    (ha : CL M r = A ++ [d]) (ha' : CL P r = (A ++ [d]) ++ [q])
    (hc : CL M d = C ++ [e]) (hd : d < q) (he : e < q)
    (ht : topped M e = true) (hl : (valuation M).v e ≤ (valuation M).v d)
    (ht' : topped P e = true) (hl' : (valuation P).v e ≤ (valuation P).v d)
    (hv : (valuation M).v r < (valuation M).v d) {G : T}
    (hr : Route ((valuation M).v r) G (psi ((valuation M).v e) z z) (psi ((valuation P).v e) z z))
    (hf : sh ((valuation M).v r) (level ((valuation M).v r) G) (input M r) = input M r) :
    Route ((valuation M).v r) G (input M r) (t2B ((valuation M).v r) (valuation P) (A ++ [d])) := by
  have hm : d ∈ CL M r := by simp [ha]
  have hc' := (h.list hd (mem_children (cl_mem_children hm)).1.ne').trans hc
  rw [List.append_assoc,List.singleton_append] at ha'
  obtain ⟨hv₁,hm₁⟩ := h.same ha ha' hd
  obtain ⟨hv₂,hm₂⟩ := h.same hc hc' he
  have hv' : (valuation P).v r < (valuation P).v d := by rwa [hv₁,hv₂]
  have hu := nest h.right.std gg ha' hc' ht' hl' hv'
  have hh := nest h.left.std hg ha hc ht hl hv
  dsimp only at hu hh
  unfold t2B at hu hh
  rw [hv₁,hv₂,hm₁,hm₂] at hu
  unfold input t2B at hf ⊢
  rw [ha,hh] at hf
  rw [ha,hh,hu]
  exact wrap hr hv hf

#print axioms Fork.nest_route

end Indirect
end Ytosk.Inverse.ThirdRow


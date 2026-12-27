import Inverse.VaultSeedJump

/-! # Two extensions at the same parent have identical lists away from the last two parents -/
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

theorem earlier_kept (H : Data M p) (hp : par M 0 p = some q)
    (hd : d ∈ CL M i) (hl : d < p) (hne : d ≠ q) : d ∈ CL (M.take p) i := by
  have hq := par_lt _ _ _ _ hp
  have hm := cl_mem_children hd
  have hi := (mem_children hm).1
  have hc : Counted M i d := of_decide_eq_true (List.mem_filter.mp hd).2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hq.le
  exact List.mem_filter.mpr ⟨by rw [children_take];simp [hm,hl],decide_eq_true
    (counted_take_of H.len (by omega) hp hl hne hc (by omega))⟩

theorem side_list (H : Data M p) (hp : par M 0 p = some q) (hq : par M 0 q = some r)
    (hi : i < q) (hr : i ≠ r) : CL M i = CL (M.take p) i := by
  have I := H.inv
  have hl := H.len
  have hx := par_lt _ _ _ _ hp
  obtain ⟨R,hR⟩ := cl_prefix hl I.r0p I.z2 I.sibDec I.z1c I.uat (hi.trans hx)
  rw [hR]
  suffices R = [] by simp [this]
  by_contra hn
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil R hn
  have hm : d ∈ CL M i := by rw [hR];exact List.mem_append_right _ hd
  have hdm := (mem_children (cl_mem_children hm)).2
  have hdp := (mem_children_iff.mp (cl_mem_children hm)).2
  have h₁ : d < p := by
    by_contra! h
    rw [show d=p by omega,hp] at hdp
    exact hi.ne (Option.some.inj hdp).symm
  have h₂ : d ≠ q := by rintro rfl;rw [hq] at hdp;exact hr (Option.some.inj hdp).symm
  have ht := earlier_kept H hp hm h₁ h₂
  have hs := cl_sorted M i
  rw [hR] at hs
  exact Nat.lt_irrefl _ ((List.pairwise_append.mp hs).2.2 d ht d hd)

structure Fork (M P : Mat) (p r q : Nat) : Prop where
  left : Data M p
  right : Data P p
  common : P.take p = M.take p
  parL : par M 0 p = some q
  parR : par P 0 p = some q
  rootL : par M 0 q = some r
  rootR : par P 0 q = some r

theorem Fork.list (h : Fork M P p r q) (hi : i < q) (hr : i ≠ r) : CL P i = CL M i := by
  rw [side_list h.left h.parL h.rootL hi hr,side_list h.right h.parR h.rootR hi hr,h.common]

theorem Fork.same {A B C : List Nat} (h : Fork M P p r q)
    (he : CL M i = A ++ d::B) (he' : CL P i = A ++ d::C) (hd : d < q) :
    (valuation P).v i = (valuation M).v i ∧ A.map (valuation P).o = A.map (valuation M).o := by
  have hm : d ∈ CL M i := by simp [he]
  have ht := earlier_kept h.left h.parL hm (hd.trans (par_lt _ _ _ _ h.parL)) hd.ne
  have hl := Extension.Walk.same h.left he ht
  have hu := Extension.Walk.same h.right he' (by rwa [h.common])
  rw [h.common] at hu
  exact ⟨hu.1.symm.trans hl.1,hu.2.1.symm.trans hl.2.1⟩

#print axioms Fork.same

end Indirect
end Ytosk.Inverse.ThirdRow


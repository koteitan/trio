import Inverse.VaultReturnTripleStart

/-! # Localize shift invariance to a single subtree -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {D U : T} {A : List (List T)}

theorem fixed_blocks (v : isOT D = true) (u : isOT U = true) (lt : D < U)
    (good : Pieces A) (stable : ∀ row ∈ A, ∀ e ∈ row, sh D U e = e) :
    sh D U (weight A) = weight A := by
  have terms := fun t ht => (good.terms t ht).1
  rw [weight,sh_omega v u lt (isOT_sumN _ terms),sh_sumN v u lt terms,List.map_cons,sh_one,
    List.map_map]
  congr 3
  apply List.map_congr_left
  intro row hr
  have items := fun e he => (good row hr e he).1
  rw [Function.comp_apply,power,sh_omega v u lt (isOT_sumN _ items),sh_sumN v u lt items]
  have same : row.map (sh D U) = row :=
    Eq.trans (List.map_congr_left (g:=id) (stable row hr)) (List.map_id _)
  rw [same]

structure LocalNode (M : Mat) (i d c : Nat) : Prop where
  inside : Anc0 M d c
  size : c < M.length
  clear : TNB M c
  visible : ∀ p, i < p → Anc0 M p c → p ≠ c → (valuation M).v i < (valuation M).v p

namespace LocalNode
variable (f : LocalNode M i d c)
include f

theorem down (high : (valuation M).v i < (valuation M).v c)
    (ch : k ∈ children M c) (ne : col M k ≠ bump M c) : LocalNode M i d k := by
  have hp := (mem_children_iff.mp ch).2
  refine ⟨f.inside.trans (anc0_of_child ch),(mem_children ch).2,?_,?_⟩
  · intro p h
    rw [hp] at h;cases h;exact ne
  intro p h a n
  rcases eq_or_ne p c with rfl|e
  · exact high
  exact f.visible p h (anc0_par a n hp) e

theorem under (hs : standard M) (hg : Good3 M (valuation M)) (hr : Rk M rk)
    (high : (valuation M).v i < (valuation M).v c)
    (par : par M 1 c = some m) (ge : (valuation M).v i ≤ (valuation M).v m)
    (ch : j ∈ children M c) (eq : col M j = bump M c) (child : k ∈ children M j) :
    LocalNode M i d k := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have cj := (mem_children_iff.mp ch).2
  have jk := (mem_children_iff.mp child).2
  have := bump_e1 eq
  have := par1_entry_lt par
  have gt := v_par1_lt (consistent hs.1 hs.2) hg hr _ j m le_rfl (mem_children ch).2
    (by omega) (t_bump_par1 ch eq par)
  refine ⟨(f.inside.trans (anc0_of_child ch)).trans (anc0_of_child child),(mem_children child).2,?_,?_⟩
  · intro p h
    rw [jk] at h;cases h
    intro e
    have := e2_of_col e
    have := grand_zero hs ch eq child
    omega
  intro p h a n
  have aj := anc0_par a n jk
  rcases eq_or_ne p j with rfl|e
  · exact ge.trans_lt gt
  rcases eq_or_ne p c with rfl|e'
  · exact high
  exact f.visible p h (anc0_par aj e cj) e'

theorem parent (hs : standard M) (hd : d ∈ children M i)
    (par : par M 1 c = some m) (lt : i < m) :
    LocalNode M i d m ∧ (valuation M).v i < (valuation M).v m := by
  have a := anc0_of_par M 1 m c par
  have ml := par_lt _ _ _ _ par
  refine ⟨⟨?_,ml.trans f.size,?_,?_⟩,f.visible m lt a ml.ne⟩
  · rcases anc0_total f.inside a with h|h
    · exact h
    by_cases e : m = d
    · rw [e];exact .refl _
    exact (lt.not_ge (anc0_par h e (mem_children_iff.mp hd).2).le).elim
  · intro p hp e
    exact par1_e2_ne_one (sInvXJ_std hs.1 hs.2).1.loc.2.1 par (e2_of_col e)
  intro p h b n
  exact f.visible p h (b.trans a) ((b.le.trans_lt ml).ne)

theorem target (hs : standard M) (hd : d ∈ children M i)
    (par : par M 1 c = some m) (lt : i < m) (jump : upg M c = some k) :
    LocalNode M i d k := by
  obtain ⟨node,gt⟩ := f.parent hs hd par lt
  obtain ⟨m',hm,hk,hi,place⟩ := upg_facts jump
  rw [par] at hm;cases hm
  have len : k < M.length := by
    have := upg_lt_len jump
    rcases place with e|⟨_,e⟩ <;> omega
  exact node.down gt (mem_children_iff.mpr ⟨len,hk⟩)
    (fun e => (par1_entry_lt par).ne ((bump_e1 e).symm.trans hi))

end LocalNode


#print axioms LocalNode.under
#print axioms LocalNode.target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

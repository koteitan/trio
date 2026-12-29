import Ytosk.V3ExpT2CR
import Inverse.VaultReturnCopyFilter

/-! # The ytosk substitution formula for a truncated raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace CopyFrame
variable {P N : Mat} (f : CopyFrame P N i d r)
include f

theorem map_value (hP : Good3 P (valuation P))
    (outside : ∀ x m, i < x → x < P.length → (par P 1 x = some m ∨ upg P x = some m) →
      m < i → (valuation N).v m = (valuation P).v m)
    (ot : isOT ((valuation N).v (i+d)) = true)
    (gt : (valuation P).v i < (valuation N).v (i+d))
    (root : ∀ c ∈ children P i, Counted P i c → TRIO.le1 P i c)
    (b : Bool) (hx : i ≤ x) (hl : x < P.length) :
    (TRIO.le1 P i x → valB (valuation N) b (x+d) =
      cond b (shO ((valuation P).v i) ((valuation N).v (i+d)) ((valuation P).o x))
        (shf ((valuation P).v i) ((valuation N).v (i+d)) ((valuation P).v x))) ∧
    (¬ TRIO.le1 P i x → valB (valuation N) b (x+d) = valB (valuation P) b x) := by
  obtain ⟨X,J⟩ := sInvXJ_std f.left.1 f.left.2
  have hp := consistent f.left.1 f.left.2
  have hn := consistent f.right.1 f.right.2
  obtain ⟨rk,hr⟩ := rk_std f.left.1 f.left.2
  have val := t2GuardVal_of X J hp hP f.zero f.tree
  have not_root (u k) (hu : upg P u = some k) : k ≠ i :=
    fun e => upg_ne_e2z hu (e.symm ▸ f.zero)
  have back (u c) (hu : i ≤ u) (hl : u < P.length) (hc : c ∈ children P u)
      (gc : TRIO.le1 P i c) : TRIO.le1 P i u :=
    guard_par (f.tree u hu hl) (mem_children_iff.mp hc).2 (mem_children hc).2 gc
  refine copy_rel (g:=TRIO.le1 P i) hn hp hP hr f.size f.valid f.kids f.counted f.bump_eq
    f.bot f.middle_zero f.mid f.jump (le1_self f.valid) ?_ ?_ ?_ ?_ ?_ ?_ ?_ val.1 val.2 outside
    rfl ot gt root _ b x (Nat.lt_succ_self _) hx hl
  · intro u h1 h2 hg
    have := f.positive u h1 h2 hg
    omega
  · intro u h1 _ hg
    obtain ⟨m,hm,gm⟩ := le1_par1_down hg h1.ne'
    exact ⟨m,hm,le1_ge gm,gm⟩
  · intro u m _ h2 hg hm _ gm
    exact hg (le1_par1_up gm hm h2)
  · intro u k h1 h2 hg _ hk
    obtain ⟨m,hu,hm,_⟩ := upg_spec hk
    obtain ⟨m',he,gm⟩ := le1_par1_down hg h1.ne'
    rw [hu] at he
    cases he
    have gk := le1_par1_up gm hm (upg_lt h2 hk)
    exact ⟨lt_of_le_of_ne (le1_ge gk) (not_root _ _ hk).symm,gk⟩
  · intro u k _ h2 hg hk _ gk
    obtain ⟨m,hu,hm,_⟩ := upg_spec hk
    obtain ⟨m',he,gm⟩ := le1_par1_down gk (not_root _ _ hk)
    rw [hm] at he
    cases he
    exact hg (le1_par1_up gm hu h2)
  · intro u c h1 h2 hc _ ng gc
    exact ng (back _ _ h1 h2 hc gc)
  intro u c k h1 h2 hc _ hk ng gk
  exact ng (back _ _ h1.le h2 hc
    (back c k (h1.trans (mem_children hc).1).le (mem_children hc).2 hk gk))

end CopyFrame


#print axioms CopyFrame.map_value
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

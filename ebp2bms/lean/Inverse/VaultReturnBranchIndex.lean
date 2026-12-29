import Inverse.VaultReturnBranchWeight

/-! # A changed index either uses the exit or reads a smaller call in the same branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {N : Mat}
namespace BranchBound
variable (f : BranchBound N M x i c d)
include f

theorem index_le (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (hn : CL N i ≠ [])
    (path : Anc0 N i j) (nb : TNB N j) (hr : rk false (j+d) < rk true n)
    (sub : ∀ k, Anc0 N i k → TNB N k → rk false (k+d) < rk false (j+d) →
      (valuation N).v k ≤ (valuation M).v (k+d))
    (step : ∀ k, Anc0 N i k → TNB N k → rk true (k+d) < rk false (j+d) →
      (valuation N).o k ≤ (valuation M).o (k+d)) :
    (valuation N).v j ≤ (valuation M).v (j+d) := by
  obtain ⟨a,b,l,len⟩ := f.limits path
  have := f.room
  have := f.len
  have := H.len
  have jl : j < N.length := by omega
  by_cases e : j = i
  · subst j; exact (f.fixed path nb hn).le
  by_cases end' : j = c
  · subst j; exact f.low
  by_cases same : (valuation (N.take (c+1))).v j = (valuation N).v j
  · rw [← (f.still _ path nb).2 same]
    exact (prior_v_le H.std f.prior (by omega : j+d < c+1+d) (by omega : c+1+d ≤ p)
      (by omega)).trans ((grow H h hh (by omega : j+d < p)).2 hr)
  have cons := consistent f.left.1 f.left.2
  have st := Sibling.take (i:=c+1) f.left
  have old := consistent st.1 st.2
  obtain ⟨X,J⟩ := sInvXJ_std f.left.1 f.left.2
  have pos : entry N 1 j ≠ 0 := by
    intro z'
    apply same
    rw [(old _ l).2,(cons _ jl).2,vRhs,vRhs,entry_take N 1 (by omega),if_pos z',if_pos z']
  have pos' := f.link.pos _ a l (by rw [entry_take N 1 (by omega)];exact pos)
  rw [entry_take M 1 (by omega)] at pos'
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
  have mj := par_lt _ _ _ _ hp
  by_cases zero : entry N 2 j = 0
  · cases jump : upg N j with
    | none =>
      have eq := read_prefix f.left f.valid (by omega : j < c+1) mj f.room.le
        (.inl (by rw [par_take N 1 _ (by omega)];exact hp))
      apply False.elim
      apply same
      rw [(old _ l).2,(cons _ jl).2,vRhs,vRhs,entry_take N 1 (by omega),entry_take N 2 (by omega),
        if_neg pos,if_neg pos,if_pos zero,if_pos zero,upg_take N (by omega),jump,
        par_take N 1 _ (by omega),hp]
      simp only [vOpt,eq]
    | some k =>
      have jump' := (upg_take N (by omega : j+1 < c+1)).trans jump
      have new := v_upg_eq cons jl pos zero jump (vOpt_ot f.good jl)
        (fun _ _ _ _ h => f.good.ot_o _ (mem_children h).2)
      obtain ⟨m',par,pc,mid,where'⟩ := upg_facts jump
      rw [hp] at par
      cases par
      rcases where' with eq|⟨_,lt⟩
      · have : k = j+1 := by omega
        subst k
        have mapped := (upg_of_take (f.link.jump _ a l _ (by omega) jump')).2
        have bot := f.link.bot _ a l
        rw [entry_take M 2 (by omega),entry_take N 2 (by omega),zero] at bot
        rw [new,upgraded h len hr pos' bot mapped]
        apply sub _ (anc_between f.exit.path _ (by have := path.le;omega) (by omega)) _
          (((h.rank _ len).2.2 pos').2.1 bot _ mapped)
        intro y py
        rw [pc] at py
        cases py
        exact fun e => (par1_entry_lt hp).ne ((bump_e1 e).symm.trans mid)
      have good := (f.valid _ f.room).1.1
      have eq := v_upg_eq old l (by rw [entry_take N 1 (by omega)];exact pos)
        (by rw [entry_take N 2 (by omega)];exact zero) jump' (vOpt_ot good l)
        (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
      exact (same (eq.trans ((read_prefix f.left f.valid (by omega : j < c+1) lt f.room.le
        (.inr jump')).trans new.symm))).elim
  have pc := p1r_child X J (anc0_of_par N 1 m j hp) mj hp zero nb
  have parent := anc0_par path (Ne.symm e) pc
  have hc := mem_children_iff.mpr ⟨jl,pc⟩
  have mapped := par1_of_child (mem_children_iff.mp (f.child parent hc)).2
    (f.rise _ _ parent mj b pc (par1_entry_lt hp))
  apply f.weight_sub h path hr pos zero hp mapped _ step
  apply sub _ parent _ (((h.rank _ len).2.2 pos').1 _ mapped)
  intro y _ e
  exact par1_e2_ne_one X.loc.2.1 hp (e2_of_col e)


theorem compare (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (hn : CL N i ≠ []) (clear : TNB N i)
    (small : rk true (i+d) < rk true n) :
    (valuation N).o i ≤ (valuation M).o (i+d) := by
  have all (m : Nat) : ∀ j, Anc0 N i j → TNB N j →
      (rk true (j+d) ≤ m → rk true (j+d) < rk true n →
        (valuation N).o j ≤ (valuation M).o (j+d)) ∧
      (rk false (j+d) ≤ m → rk false (j+d) < rk true n →
        (valuation N).v j ≤ (valuation M).v (j+d)) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j path nb
      constructor
      · intro le hr
        have dec := (h.rank _ (f.limits path).2.2.2).1
        apply f.output_le h hh path nb hr ((ih _ (dec.trans_le le) j path nb).2 le_rfl (dec.trans hr))
        intro k a b lt
        exact (ih _ (lt.trans_le le) k a b).1 le_rfl (lt.trans hr)
      intro le hr
      apply f.index_le H h hh hn path nb hr
      · intro k a b lt
        exact (ih _ (lt.trans_le le) k a b).2 le_rfl (lt.trans hr)
      intro k a b lt
      exact (ih _ (lt.trans_le le) k a b).1 le_rfl (lt.trans hr)
  exact (all _ i (.refl _) clear).1 le_rfl small

end BranchBound
#print axioms BranchBound.compare


#print axioms BranchBound.index_le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

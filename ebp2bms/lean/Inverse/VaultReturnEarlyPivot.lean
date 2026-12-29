import Inverse.VaultReturnEarlyHit

/-! # A raised return to an old step also gives a peak -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem EarlyHit.limit (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : Early M d j t s q)
    (w : EarlyHit M d j t s q c k) : add ((valuation M).v k) (omega one) ≤ (valuation (M.take (d+t+1))).v c := by
  obtain ⟨A,he⟩ := w.last
  have hc : c ∈ CL (M.take (d+t+1)) (d+s) := by simp [bad.branch.appears_last ctx.window hv,he]
  have old : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨mid,hz⟩ := bad.branch.toRaisedAt.before_high H.std bad.branch.top old
    (bad.branch.leftward old).le
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children hc
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have hin := ha'
  rw [List.length_take] at hin
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 c := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    omega
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hc (by omega) (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide)
  rw [hpar] at hgt
  have child := cl_mem_children w.child
  have hk' := (mem_children child).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp w.child).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have := w.raised
  by_cases bot : entry M 2 k = 0
  · rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) bot (by omega),add_assoc',
      show add one (omega one) = omega one by decide,bad.equal]
    exact hgt
  have hpar' := par1_of_child (mem_children_iff.mp child).2
    (by omega : entry M 1 (j+s) < entry M 1 k)
  have sub := (h.rank _ hk').1.trans (rank.trans ctx.small)
  have pr : Pieces (blocks M (valuation M) k) := by
    apply pieces_iff.mpr
    intro b hb eb v hv'
    have hvk := (((h.rank _ hk').2.2 (by omega)).2.2 bot b hb eb v hv').trans sub
    exact ⟨h.out _ (mem_children hv').2 hvk,o_psi_form h.cons (mem_children hv').2⟩
  have pl : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) c) :=
    pieces_iff.mpr (fun _ _ _ _ hk => single_o cons hg (mem_children hk).2)
  have right := subscript h.cons hk' (by omega) bot hpar'
    (h.sub _ hr ((h.rank _ hr).1.trans ctx.small)) pr
  have left := subscript cons ha' (by omega)
    (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide) hpar (hg.ot_v _ hl) pl
  rw [bad.equal] at right
  have lt := w.lower
  rw [right,left] at lt ⊢
  have le : omega one ≤ weight (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) c) := by
    change add ((valuation (M.take (d+t+1))).v (d+s)) (omega one) ≤ _ at hgt
    rw [left] at hgt
    exact le_of_not_gt fun h => hgt.not_gt (add_lt_add_left _ h)
  exact (add_le_add_left _ le).trans_eq (add_omega_absorb lt)

theorem EarlyHit.pivot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : Early M d j t s q)
    (w : EarlyHit M d j t s q c k) :
    ∃ a, k ≤ a ∧ HighReturn M rk (j+s) a ∧ (valuation M).v a = (valuation M).v k ∧
      oldArg M (d+s) (d+t) ≤ argAt M a := by
  obtain ⟨A,he⟩ := w.last
  have hc : c ∈ CL (M.take (d+t+1)) (d+s) := by simp [bad.branch.appears_last ctx.window hv,he]
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have good := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hr : j+s < M.length := by omega
  have hm := cl_mem_children w.child
  have hk := (mem_children hm).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp w.child).2
  have rank := (h.rank _ hr).2.1 _ hm cnt.1 cnt.2
  have high : entry M 1 (j+s) < entry M 1 k := by have := w.raised;omega
  have hp := par1_of_child (mem_children_iff.mp hm).2 high
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have witness : ∃ a, (a = k ∨ a ∈ CL M k ∧ entry M 1 a = entry M 1 k) ∧
      entry M 2 a = 0 ∧ (valuation M).v a = (valuation M).v k ∧
      oldArg M (d+s) (d+t) ≤ argAt M a := by
    by_cases hz' : entry M 2 k = 0
    · exact ⟨_,.inl rfl,hz',rfl,w.reaches⟩
    obtain ⟨b,e,hot,eq⟩ := w.form
    obtain ⟨a,ha,bot,mid,v,ge⟩ := one_child_reaches H h hh
      (fun nn h => ctx.prior nn (h.trans rank)) hm high (by have := X.z2 k;omega)
      (rank.trans ctx.small) hot w.lower (eq.symm.trans_le w.reaches)
    exact ⟨a,.inr ⟨ha,mid⟩,bot,v,eq.trans_le ge⟩
  obtain ⟨a,place,bot,eq,ge⟩ := witness
  have facts : k ≤ a ∧ a < M.length ∧ par M 1 a = some (j+s) ∧ rk true a < rk true (j+s) := by
    rcases place with rfl|⟨ha,mid⟩
    · exact ⟨le_rfl,hk,hp,rank⟩
    have child := cl_mem_children ha
    obtain ⟨ka,al⟩ := mem_children child
    have cnt' : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨ka.le,al,par1_same_of_eq al (mem_children_iff.mp child).2 mid hp,
      ((h.rank _ hk).2.1 _ child cnt'.1 cnt'.2).trans rank⟩
  obtain ⟨ka,al,par,small⟩ := facts
  have lim := w.limit H hv h ctx bad
  rw [← eq] at lim
  have non : ¬ Thin M a := by
    intro thin
    have bound := thin.argument H h hh (good.ot_v _ (mem_children (cl_mem_children hc)).2)
      al (small.trans ctx.small) (fun nn hr => ctx.prior nn (hr.trans small)) lim
    obtain ⟨b,e,hot,form⟩ := w.form
    apply bound.not_ge
    apply le_trans _ ge
    rw [form]
    exact (psi_le_psi_arg (z_le _)).trans ((le_add_left_self hot _).trans (AT0.add_le_step hot))
  have first : a+1 ∈ children M a := by
    by_contra hn
    exact non ⟨bot,fun _ h => (hn (first_child h)).elim⟩
  have h₂ : entry M 2 (a+1) ≠ 0 := fun hz => non (thin_of_first H.std bot hz)
  have h₁ : entry M 1 a < entry M 1 (a+1) := by
    by_contra! le
    have level : Level M a := ⟨bot,fun _ hc => (child_mid H.std first hc (mem_children hc).1).trans le⟩
    exact h₂ (level.child_zero H.std first)
  have := X.r1s _ _ (mem_children_iff.mp first).2
  have := X.z2 (a+1)
  refine ⟨a,ka,⟨?_,par,bot,first,by omega,by omega,small⟩,eq,ge⟩
  rcases place with rfl|⟨ha,mid⟩
  · exact .inl w.child
  exact .inr ⟨_,w.child,ha,mid.symm⟩


theorem Peaks.early_hit (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : Peaks M p n rk) (bad : Early M d j t s q) (w : EarlyHit M d j t s q c k) : False := by
  obtain ⟨a,le,high,eq,ge⟩ := w.pivot H hv h hh ctx bad
  obtain ⟨A,he⟩ := w.last
  have old : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  have lt := bad.branch.leftward old
  obtain ⟨mid,hz⟩ := bad.branch.toRaisedAt.before_high H.std bad.branch.top old lt.le
  apply no _ _ _ _ ctx sharp q c a
  have later : shk d (j-d) c ≤ shk d (j-d) q := by
    have := (mem_children (cl_mem_children old)).1
    rw [shk,if_pos (by omega),shk,if_pos (by omega)];omega
  exact ⟨bad.branch.toRaisedAt,bad.branch.top,bad.equal,high,lt.le,later.trans (w.later.trans le),
    mid,hz,by rw [eq];exact w.limit H hv h ctx bad,A,.inr ⟨he,lt⟩,by rw [← he];exact ge⟩

#print axioms Peaks.early_hit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

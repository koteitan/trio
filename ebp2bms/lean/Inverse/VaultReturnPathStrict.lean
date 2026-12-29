import Inverse.VaultReturnLastPath

/-! # Strict propagation through a column path of arbitrary length -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def pathLt (M : Mat) (d j t u : Nat) (mode : Bool) : Prop :=
  if mode then (valuation M).o (j+u) < (valuation (M.take (d+t+1))).o (d+u)
  else (valuation M).v (j+u) < (valuation (M.take (d+t+1))).v (d+u)

set_option maxHeartbeats 1200000 in
theorem Fence.walk (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (f : Fence M d j t s r)
    (last : rk false (j+r) < rk true (j+s) → pathLt M d j t r false)
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [b]) (hb : b ≤ d+r)
    (path : ColPath (M.take (d+t)) (true,b) (false,d+r)) :
    (valuation M).o (shk d (j-d) b) < (valuation (M.take (d+t+1))).o b := by
  have g := f.window
  have := g.before
  have := g.size
  have := f.limits
  have ht := Sibling.take (i:=d+t) H.std
  have hg := (hv _ (by omega : d+t < M.length)).1.1
  have X := (sInvXJ_std ht.1 ht.2).1
  obtain ⟨w,hw⟩ := rk_std ht.1 ht.2
  have hm : d+s < (M.take (d+t)).length := by rw [List.length_take];omega
  have ready : Ready (M.take (d+t)) (valuation (M.take (d+t))) w (d+s) :=
    ⟨consistent ht.1 ht.2,hw,hm,fun i hi _ => hg.ot_v i hi,fun i hi _ => hg.ot_o i hi⟩
  have bot : entry (M.take (d+t)) 2 (d+s) = 0 := by
    rw [entry_take M 2 (by omega),(g.same s (by omega)).2.2,f.rise.bottom]
  have ep : par (M.take (d+t)) 1 (d+r) = some (d+s) := by
    rw [par_take M 1 _ (by omega),f.source.1]
  have guard : Guard (M.take (d+t)) (d+s) (d+r) :=
    ⟨anc0_of_par _ 1 _ _ ep,le1_par1_up (le1_self hm) ep (by rw [List.length_take];omega)⟩
  suffices ∀ l u mode, rk mode (j+u) = l → s < u → u ≤ r →
      w mode (d+u) < w true (d+s) → rk mode (j+u) < rk true (j+s) →
      ColPath (M.take (d+t)) (mode,d+u) (false,d+r) → pathLt M d j t u mode by
    have mem : b ∈ CL (M.take (d+t)) (d+s) := by simp [he]
    have cnt : Counted (M.take (d+t)) (d+s) b := of_decide_eq_true (List.mem_filter.mp mem).2
    have lt := (hw _ hm).2.1 _ (cl_mem_children mem) cnt.1 cnt.2
    have hr := (ctx.slot hv h he).2
    have hsb := (mem_children (cl_mem_children mem)).1
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ b)
    rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hr ⊢
    exact this _ u true rfl (by omega) (by omega) lt hr path
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro u mode eq lo hi le hr hp
    have sub := ctx.desc (by omega : u < t) hr
    rcases hp.cases_head with e|⟨a,step,tail⟩
    · obtain ⟨rfl,e⟩ := Prod.mk.inj e
      obtain rfl : u = r := by omega
      exact last hr
    have lt := (decreases hw step).trans le
    cases step with
    | @counted _ k L _ e =>
      have mem : k ∈ CL (M.take (d+t)) (d+u) := by simp [e]
      have child := cl_mem_children mem
      have := (mem_children child).1
      rw [children_take,List.mem_filter] at child
      have := f.child lo hi child.1
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ k)
      apply sub.inactive_step H hv h hh (f.inactive lo hi).2 e
      rw [show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega]
      intro sm
      exact ih _ (sm.trans_eq eq) v true rfl (by omega) (by omega) lt (sm.trans hr) tail
    | uncounted =>
      by_contra hn
      have rev : (valuation (M.take (d+t+1))).o (d+u) ≤ (valuation M).o (j+u) := le_of_not_gt hn
      have sm := (h.rank _ (by omega : j+u < M.length)).1
      have ht : (valuation M).v (j+u) < (valuation (M.take (d+t+1))).v (d+u) :=
        ih _ (sm.trans_eq eq) u false rfl lo hi lt (sm.trans hr) tail
      exact ht.ne (sub.tie_or_bad H hv h hh rev).equal
    | @upgrade _ k _ _ _ hu =>
      by_cases e : u = r
      · subst u;exact last hr
      have hk := end_guard ready X.toSInv bot tail lt guard
      have hsk : d+s < k := lt_of_le_of_ne hk.1.le (by
        intro he
        have hz := upg_target_e2 hu
        rw [← he,bot] at hz
        omega)
      have hk' : k ≤ d+r := by
        obtain ⟨_,_,_,_,e'|⟨_,h'⟩⟩ := upg_spec hu <;> omega
      rw [upg_take M (by omega)] at hu
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ k)
      apply f.jump_step hv h lo.le (by omega) (by omega) sub.small hu
      intro sm
      exact ih _ (sm.trans_eq eq) v false rfl (by omega) (by omega) lt (sm.trans hr) tail
    | @bump _ i k J R K _ _ _ ch ec _ row =>
      have ci : i ∈ children (M.take (d+t)) (d+u) := by simp [ch]
      have ck : k ∈ children (M.take (d+t)) i := by simp [row]
      have := (mem_children ci).1
      have := (mem_children ck).1
      rw [children_take,List.mem_filter] at ci ck
      have := f.child lo hi ci.1
      rw [col_take M (by omega),bump_take M (by omega)] at ec
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
      have := f.child (by omega : s < v) (by omega) ck.1
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ k)
      apply sub.grand_step H hv h hh (fun g h' hl => sharp g h' (hl.trans hr))
        (by omega : v < t) (by omega : a < t) ⟨ci.1,ec⟩ ck.1
      intro sm
      exact ih _ (sm.trans_eq eq) a true rfl (by omega) (by omega) lt (sm.trans hr) tail

#print axioms Fence.walk
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

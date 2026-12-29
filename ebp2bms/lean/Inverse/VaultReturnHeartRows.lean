import Inverse.VaultReturnRootRead

/-! # Exact substitution on all counted terms of matched prefixes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem CopyFrame.row {P N : Mat} (f : CopyFrame P N i d r) (hP : Good3 P (valuation P))
    (outside : ∀ x m, i < x → x < P.length → (par P 1 x = some m ∨ upg P x = some m) →
      m < i → (valuation N).v m = (valuation P).v m)
    (ot : isOT ((valuation N).v (i+d)) = true)
    (gt : (valuation P).v i < (valuation N).v (i+d))
    (root : ∀ c ∈ children P i, Counted P i c → TRIO.le1 P i c) :
    kids N (i+d) = (kids P i).map (sh ((valuation P).v i) ((valuation N).v (i+d))) := by
  have cons := consistent f.left.1 f.left.2
  obtain ⟨rk,hr⟩ := rk_std f.left.1 f.left.2
  have ready : Ready P (valuation P) rk i :=
    ⟨cons,hr,f.valid,fun _ hl _ => hP.ot_v _ hl,fun _ hl _ => hP.ot_o _ hl⟩
  rw [Divergence.kids,Divergence.kids,f.cl le_rfl f.valid,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  have hm := cl_mem_children hc
  obtain ⟨ic,hl⟩ := mem_children hm
  have gc := root c hm (of_decide_eq_true (List.mem_filter.mp hc).2)
  have higher := strict_guard ready gc ic.ne' ((hr _ hl).1.trans (rank_at_child ready hc))
  have eq := (f.map_value hP outside ot gt root true ic.le hl).1 gc
  simp only [valB,cond_true] at eq
  simp only [Function.comp_apply,eq,o_cl_eq cons hP hl,shO_eq_sh higher]

theorem Heart.rows (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (f : Heart M i (i+d) r)
    (hr : rk false (i+d) < rk true n) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) (ht : 0 < t) :
    kids (M.take (i+d+t)) (i+d) =
      (kids (M.take (i+t)) i).map (sh ((valuation M).v i) ((valuation M).v (i+d))) := by
  have frame := f.frame hs pos match' hl ht
  have := f.before
  have good := (hv _ (by omega : i+t < M.length)).1.1
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with he|more
  · have hem : CL (M.take (i+t)) i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨ic,l⟩ := mem_children (cl_mem_children hc)
      rw [List.length_take] at l
      omega
    simp only [Divergence.kids,frame.cl le_rfl frame.valid,hem,List.map_nil]
  obtain ⟨left,right⟩ := f.fixed_roots hs hv pos match' hl more
  rw [← left,← right]
  apply frame.row good _ (by rw [right];exact h.sub _ f.guard.2.1 hr)
    (by rw [left,right];exact strict_guard h f.guard f.before.ne' hr)
    (f.guarded_children hs match' hl)
  intro x m hx hl' he hm
  rw [List.length_take] at hl'
  rw [read_prefix hs hv (by omega : x < i+t) (by omega : m < x) (by omega) he]
  apply read_prefix hs hv (by omega : x < i+d+t) (by omega : m < x) hl
  rcases he with e|e
  · left
    rwa [par_take M 1 _ (by omega),← par_take M 1 _ (by omega : x < i+t)]
  obtain ⟨lt,eq⟩ := upg_of_take e
  rw [upg_take M (by omega)]
  exact .inr eq


#print axioms Heart.rows
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

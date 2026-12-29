import Inverse.VaultReturnHighRow

/-! # A newly counted term beats the entire right tail -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Outrun.snoc {L P R K : List T} {y : T}
    (hl : L = P ++ [y]) (hr : K = P ++ R) (small : ∀ x ∈ R, x < y) : Outrun L K := by
  subst L K
  cases R with
  | nil => exact .inl ⟨y,[],by simp⟩
  | cons x r => exact .inr ⟨P,[],r,y,x,rfl,rfl,small _ List.mem_cons_self⟩

theorem OutputFailure.outrun_new (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s (d+t))
    (hz : entry M 2 (d+t) = 1) (hc : d+t ∈ CL (M.take (d+t+1)) (d+s))
    (hf : Fresh M d j t s) :
    Outrun (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hu := bad.direct_right H hv h hh ctx rise.child hc
  obtain ⟨P,R,left,right,all⟩ := Chain.fresh_lists H.std hv g ctx.within hc hu hf
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children hc
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 (d+t) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    have := rise.rise
    omega
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hc (by omega) (by rw [entry_take M 2 (by omega : d+t < d+t+1),hz];decide)
  rw [hpar] at hgt
  change add ((valuation (M.take (d+t+1))).v (d+s)) (omega Ytosk.one) ≤ _ at hgt
  rw [← bad.equal] at hgt
  have small : ∀ e ∈ R, e < (valuation (M.take (d+t+1))).o (d+t) := by
    intro e hm
    obtain ⟨k,hk,hk',rfl⟩ := all _ hm
    have child := cl_mem_children hk
    have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
    have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
    rw [(output h hh (mem_children child).2 (rank.trans ctx.small)).1,o_cl_eq cons hg ha']
    apply psi_lt_psi_z_iff.mpr
    left
    apply lt_of_lt_of_le _ hgt
    rcases ctx.new_shape H rise.child child hk' with low|⟨eq,zero⟩
    · exact (ctx.lower_tail H h hh rise.bottom hk low).trans_lt (lt_add_principal _ _ _)
    rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) zero (by omega)]
    exact add_lt_add_left _ (by decide)
  exact Outrun.snoc left right small

theorem Revealed.outrun (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (v : Revealed M d j t s c)
    (hf : Fresh M d j t s) : Outrun (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have fresh := hf
  obtain ⟨P,L,R,hP,hL,hR,_⟩ := hf
  have left : kids (M.take (d+t+1)) (d+s) = P ++ [(valuation (M.take (d+t+1))).o c] := by
    have el := congrArg (List.drop P.length) hL
    unfold Divergence.kids at el
    rw [v.appears_last g hv,List.map_append,List.map_singleton,List.drop_left,
      show P.length = ((CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o).length by
        rw [List.length_map,hP,g.cl_length ctx.within],List.drop_left] at el
    rwa [el]
  obtain ⟨K,hK⟩ := cl_extend H.std hv g.size.le (j+s)
  have er := congrArg (List.drop P.length) hR
  unfold Divergence.kids at er
  rw [hK,List.map_append,List.drop_left,
    show P.length = ((CL (M.take (j+t)) (j+s)).map (valuation M).o).length by
      rw [List.length_map,hP],List.drop_left] at er
  have all (e) (hm : e ∈ R) :
      ∃ k ∈ CL M (j+s), shk d (j-d) c ≤ k ∧ (valuation M).o k = e := by
    rw [← er] at hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    exact ⟨k,by rw [hK];exact List.mem_append_right _ hk,v.tail g hv hK hk,rfl⟩
  have small (e) (hm : e ∈ R) : e < (valuation (M.take (d+t+1))).o c := by
    obtain ⟨k,hk,le,rfl⟩ := all _ hm
    exact v.smaller H hv h hh ctx sharp bad fresh hk le
  exact Outrun.snoc left hR small


#print axioms OutputFailure.outrun_new
#print axioms Revealed.outrun
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultReturnRevealTail

/-! # If all old slots agree, a newly counted old child forces a raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem strict_append_old (H : Data M p) (hg : Good3 M (valuation M))
    (hx : x < p) (hcl : CL M x = CL (M.take p) x ++ [k]) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have mono := (Truncation.erase H.std H.len hg H.pre.ot_o).2
  have hl := H.len
  have hm : k ∈ CL M x := by simp [hcl]
  have hs := Sibling.take (i:=p) H.std
  have cons := consistent H.std.1 H.std.2
  have old := consistent hs.1 hs.2
  have hxp : x < (M.take p).length := by rw [lenT hl];omega
  by_contra rev
  apply rev
  have eq : (CL (M.take p) x).map (valuation M).o =
      (CL (M.take p) x).map (valuation (M.take p)).o := by
    rcases nil_or_snoc (CL (M.take p) x) with e|⟨A,c,e⟩
    · simp only [e,List.map_nil]
    have hc : c ∈ CL (M.take p) x := by simp [e]
    have hcp := (mem_children (cl_mem_children hc)).2
    rw [lenT hl] at hcp
    rcases lt_or_eq_of_le (mono c hcp).1 with lt|ec
    · exact (rev (strict_last H hg e lt)).elim
    rw [e,List.map_append,List.map_append,List.map_singleton,List.map_singleton,ec,
      (extend_step H e).choose_spec.2.1]
  obtain ⟨_,w,b,ew⟩ := single_o cons hg (mem_children (cl_mem_children hm)).2
  rw [o_cl_eq old H.pre hxp,o_cl_eq cons hg (by omega : x < M.length)]
  apply psi_lt_psi_z_iff.mpr
  rcases lt_or_eq_of_le (mono x hx).2 with lt|ev
  · exact .inl lt
  refine .inr ⟨ev,?_⟩
  rw [ev]
  apply Divergence.compare (cl_vals cons hg (by omega : x < M.length)) (cl_vals old H.pre hxp)
  refine ⟨(CL (M.take p) x).map (valuation M).o,[],[],w,b,
    by rw [hcl,List.map_append,List.map_singleton,ew],
    by rw [eq,List.append_nil],?_⟩
  intro _ _ he
  contradiction

namespace Revealed
theorem tail (g : Chain M d j t) (hv : Prior M) (v : Revealed M d j t s c)
    {R : List Nat} (he : CL M (j+s) = CL (M.take (j+t)) (j+s) ++ R)
    (hk : k ∈ R) : shk d (j-d) c ≤ k := by
  by_contra! lt
  have hc := (v.right g).1
  have := g.before
  have := g.size
  have := (mem_children v.child).1
  have := v.old
  have early := cl_earlier hc (show k ∈ CL M (j+s) by rw [he];exact List.mem_append_right _ hk) lt
  have hp : Prior (M.take (j+t)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  have hl : shk d (j-d) c < j+t := by rw [shk,if_pos (by omega)];omega
  obtain ⟨L,hL⟩ := cl_extend (Sibling.take g.std) hp
    (by rw [List.length_take];omega : shk d (j-d) c ≤ (M.take (j+t)).length) (j+s)
  rw [List.take_take,min_eq_left (by omega)] at hL
  have order := cl_sorted M (j+s)
  rw [he,hL] at order
  exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _ (List.mem_append_left _ early) _ hk)

theorem fresh_rewrite (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (v : Revealed M d j t s c)
    (hf : Fresh M d j t s) : ∃ k, LastRewrite M d j t s c c k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have cut : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [cut];exact (hv _ (by omega)).1.1⟩
  have grow := strict_append_old (k:=c) data hg (by omega : d+s < d+t)
    (by rw [cut];exact v.appears_last g hv)
  rw [cut] at grow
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
  obtain ⟨k,le,w⟩ := bad.last_rewrite H hv h hh ctx sharp v.bottom grow v.appears left hR small all
  exact ⟨k,w,⟨_,v.appears_last g hv⟩,le_rfl,v.rise,v.top,le⟩

end Revealed

#print axioms Revealed.fresh_rewrite
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

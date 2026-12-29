import Inverse.VaultReturnPeerBound

/-! # Comparing the step immediately before the new child

This is the contribution of the old list of indices with the new
values. A strict gain at its last index makes this intermediate
output strictly larger than the output before extension.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def beforeLeaf (M : Mat) (x a : Nat) :=
  let v := (valuation (M.take (a+1))).v x
  psi v (spArg v z (sumN ((CL (M.take a) x).map (valuation (M.take (a+1))).o))) z

structure Breach (M : Mat) (d j t s : Nat) : Prop where
  child : d+t ∈ children M (d+s)
  zero : entry M 2 (d+t) = 0
  bottom : entry M 2 (j+s) = 0
  rise : entry M 1 (d+t) = entry M 1 (d+s)+1
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  reaches : beforeLeaf M (d+s) (d+t) ≤ (valuation M).o (j+s)
  last : ∃ A c, CL (M.take (d+t)) (d+s) = A ++ [c] ∧
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c

theorem initial_row {A R : List T} (h : Row (A ++ R)) : Row A :=
  ⟨fun _ ha => h.1 _ (List.mem_append_left _ ha),(List.pairwise_append.mp h.2).1⟩

theorem strict_before (H : Data M p) (hg : Good3 M (valuation M)) {A : List Nat}
    (he : CL (M.take p) x = A ++ [c])
    (lt : (valuation (M.take p)).o c < (valuation M).o c) :
    (valuation (M.take p)).o x < psi ((valuation M).v x)
      (spArg ((valuation M).v x) z (sumN ((CL (M.take p) x).map (valuation M).o))) z := by
  have hm : c ∈ CL (M.take p) x := by simp [he]
  have hsize := (mem_children (cl_mem_children hm)).2
  have hxp := (mem_children (cl_mem_children hm)).1.trans hsize
  have hc := hsize
  rw [lenT H.len] at hc
  have hl := H.len
  have hx := (mem_children (cl_mem_children hm)).1
  have hs := Sibling.take (i:=p) H.std
  have cons := consistent H.std.1 H.std.2
  have old := consistent hs.1 hs.2
  obtain ⟨R,er,eq,ev⟩ := extend_step H he
  obtain ⟨_,w,b,ew⟩ := single_o cons hg (by omega : c < M.length)
  have row : Row ((CL (M.take p) x).map (valuation M).o) := by
    have hrow : Row ((CL M x).map (valuation M).o) := cl_vals cons hg (by omega : x < M.length)
    rw [er,← List.singleton_append,← List.append_assoc,List.map_append] at hrow
    rw [he]
    exact initial_row hrow
  rw [o_cl_eq old H.pre hxp,ev]
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨rfl,?_⟩
  apply Divergence.compare row (cl_vals old H.pre hxp)
  refine ⟨A.map (valuation M).o,[],[(valuation (M.take p)).o c],w,b,
    by rw [he,List.map_append,List.map_singleton,ew],
    by rw [he,List.map_append,List.map_singleton,eq],?_⟩
  intro a z' hm'
  have e := List.mem_singleton.mp hm'
  refine ⟨e.trans_lt (lt.trans_eq ew),?_⟩
  intro hy _ ha
  rcases bare H hc e.symm ew with h|h
  · subst z';exact ((z_le _).not_gt hy).elim
  exact (ha.ne h).elim


theorem Stage.slot (hv : Prior M) (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) {A : List Nat}
    (he : CL (M.take (d+t)) (d+s) = A ++ [c]) :
    shk d (j-d) c ∈ CL M (j+s) ∧ rk true (shk d (j-d) c) < rk true (j+s) := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have e := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,he,List.map_append,
    List.map_singleton] at e
  have hm : shk d (j-d) c ∈ CL M (j+s) := by
    obtain ⟨l,hl⟩ := cl_extend g.std hv g.size.le (j+s)
    simp [hl,e]
  have cnt : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hm).2
  exact ⟨hm,(h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2⟩

theorem Breach.strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (b : Breach M d j t s) :
    (valuation (M.take (d+t))).o (d+s) < beforeLeaf M (d+s) (d+t) := by
  have g := ctx.window
  have := g.before
  have := g.size
  obtain ⟨A,c,he,lt⟩ := b.last
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hxc,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have hr := (ctx.slot hv h he).2.trans ctx.small
  have gt := (g.old_le H hv h hh (by omega) (by omega : c < d+t) hr).trans_lt lt
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  unfold beforeLeaf
  rw [← ht]
  exact strict_before data (hv _ (by omega)).1.1 (by rw [ht,he] : _ = A ++ [c]) (by rw [ht];exact gt)


theorem Immediate.slot_le (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : Immediate M i k) (ih : BelowRank M rk r)
    (he : Aligned M i k t) (ha : a < t) (hl : k+a < M.length)
    (hr : rk true (k+a) < r) (hr' : rk true (i+a) < rk true n) :
    (valuation M).o (k+a) ≤ (valuation M).o (i+a) := by
  have := H.len
  have := (mem_children f.child).1
  have hd := anc0_e0_lt f.path (mem_children f.child).1.ne
  apply le_trans _ ((grow H h hh (by omega : i+a < p)).1 hr')
  rcases f.compare H.std with full|⟨u,g⟩
  · have eq := (f.synced H.std hv (by omega) full _ le_rfl a (by omega)).1
    rw [show k+(M.length-k) = M.length by omega,List.take_length] at eq
    rw [← eq]
    exact prior_le H.std hv (by omega) (by omega) (by omega)
  have hau : a < u := by
    by_contra! le
    obtain ⟨h₀,h₁,h₂⟩ := he u (by omega)
    have drop := g.drop
    rw [entry_col M (k+u)] at drop
    simp only [TRIO.collt] at drop
    omega
  have win : Chain M i k u := ⟨g,H.std,.direct f g,f.synced H.std hv g.size.le g.same⟩
  have ho : (valuation M).o (k+a) ≤ (valuation (M.take (i+u+1))).o (i+a) :=
    ih win true a hau hr
  have := g.size
  exact ho.trans (prior_le H.std hv (by omega) (by omega) (by omega))

theorem Chain.link (g : Chain M d j t) (hs : s < t) (len : s+u = t)
    (g' : Chain M (d+s) k u) :
    Aligned M (j+s) k u := by
  intro a ha
  have e := (g.same s hs).1
  obtain ⟨h₀,h₁,h₂⟩ := g.same (s+a) (by omega)
  simp only [← Nat.add_assoc] at h₀ h₁ h₂
  obtain ⟨e₀,e₁,e₂⟩ := g'.same a ha
  exact ⟨by omega,h₁.symm.trans e₁,h₂.symm.trans e₂⟩

#print axioms Immediate.slot_le
#print axioms Breach.strict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

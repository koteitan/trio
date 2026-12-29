import Inverse.VaultReturnExtraShape

/-! # Excluding an excess above the successor level at any ordinary gap -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem ExtraHigh.reveal (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (v : Revealed M d j t s c) (ex : ExtraHigh M d j t s k)
    (le : shk d (j-d) c ≤ k) : False := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have hr : j+s < M.length := by omega
  have hk := ex.counted
  have hf := ex.fresh
  apply (ex.bound c (v.appears_last g hv)).not_gt
  by_cases mem : shk d (j-d) c ∈ CL M (j+s)
  · have lt := v.counted_smaller H hv h hh ctx mem
    rcases lt_or_eq_of_le le with lt'|eq
    · obtain ⟨A,B,he⟩ := List.append_of_mem mem
      have hm : k ∈ B := by
        rw [he] at hk
        rcases List.mem_append.mp hk with h|h
        · exact (lt'.not_ge ((sib_order (cl_sorted _ _) he).1 _ h).le).elim
        exact (List.mem_cons.mp h).resolve_left lt'.ne'
      have dec := hh _ hr ctx.small
      change ((CL M (j+s)).map (valuation M).o).Pairwise _ at dec
      rw [he,List.map_append,List.map_cons] at dec
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp dec).2.1).1 _
        (List.mem_map_of_mem hm)).trans_lt lt
    rwa [← eq]
  have child := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have ht := Sibling.take (i:=d+t+1) H.std
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hcl := (mem_children (cl_mem_children v.appears)).2
  obtain ⟨hc,mid,bot,_⟩ := v.right g
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp child).2
  have hq := (mem_children_iff.mp hc).2
  have := X.r1s _ _ hp
  have := X.z2 k
  obtain ⟨higher,high⟩ := ex.shape H h hh ctx v.bottom
  have eq : col M (shk d (j-d) c) = col M k := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ hq,mid,bot,high]
    rw [show entry M 1 k = entry M 1 (j+s)+1 by omega]
  have top : topped M (shk d (j-d) c) = true := by
    have hn : ¬ Counted M (j+s) (shk d (j-d) c) := fun h =>
      mem (List.mem_filter.mpr ⟨hc,decide_eq_true h⟩)
    exact ((not_counted_iff hn).resolve_left (by intro e;have := bump_e1 e;omega)).2
  obtain ⟨small,ev⟩ := v.fresh_rank H hv h hh ctx sharp hf
  have bound := topped_peer H hv h hh ctx.lower hc child
    (lt_of_le_of_ne le (by intro e;subst k;contradiction)) eq top (small.trans ctx.small) rank
  rw [ev] at bound
  apply bound.trans_lt
  rw [o_cl_eq cons hg hcl]
  obtain ⟨leaf,hz,_⟩ := v.leaf g
  have floor := counted_floor cons hg (zero_take leaf hz (by omega : d+t < d+t+1))
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans_le floor⟩)

theorem Stage.no_extra (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (zero : entry M 2 (j+s) = 0) (ex : ExtraHigh M d j t s k) : False := by
  obtain ⟨c,rise,hz,lt,le⟩ := ex.branch H hv h hh ctx zero
  have g := ctx.window
  by_cases old : c ∈ CL (M.take (d+t)) (d+s)
  · obtain ⟨A,he⟩ := last_on_path old rise.path
    exact (ctx.strict_slot H hv h hh sharp he rise.path).1.ne
      (Chain.fresh_agree H.std hv g ctx.within ex.fresh he)
  by_cases new : c ∈ CL (M.take (d+t+1)) (d+s)
  · exact ex.reveal H hv h hh ctx sharp ⟨rise,hz,lt,old,new⟩ le
  have := (mem_children rise.child).1
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c-1)
  obtain rfl : c = d+r+1 := by omega
  obtain ⟨jump,top⟩ := rise.unseen H.std (by omega) new
  have f : Fence M d j t s r := ⟨g,rise,by simpa using jump⟩
  obtain ⟨A,b,he,le,hp⟩ := f.last_path old
  have gt := f.walk H hv h hh ctx sharp (f.earlier_jump H hv h hh ctx sharp top (by omega)) he le hp
  exact gt.ne (Chain.fresh_agree H.std hv g ctx.within ex.fresh he)

theorem Stage.no_high_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (zero : entry M 2 (j+s) = 0) :
    ¬ HighLoss ((valuation M).v (j+s)) (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  intro loss
  obtain ⟨k,extra⟩ := ctx.extra_high hv h hh loss
  exact ctx.no_extra H hv h hh sharp zero extra


#print axioms Stage.no_high_loss
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

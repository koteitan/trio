import Inverse.Continuity

/-! # Transfer the last subscript through the initial (111)(211)(310) blocks -/
namespace Ytosk.Inverse.Continuity
open T Relation Forest Markers
variable {k n i : Nat} {x : T} {M : Mat} {ρ : Valn}

structure Spine (M : Mat) (k : Nat) : Prop where
  size : width k ≤ M.length
  pre : M.take (width k) = chunk k
  past : ∀ j, width k ≤ j → j < M.length → 2 ≤ entry M 0 j
  safe : ∀ j, width k ≤ j → j < M.length → upg M j ≠ some 1
  bumps : ∀ j ∈ children M (width k-2), col M j = bump M (width k-2)

namespace Spine
variable (h : Spine M k)
include h
theorem col' (hi : i < width k) : col M i = col (chunk k) i := by
  rw [← col_take _ hi,h.pre]

theorem ent (hi : i < width k) (r : Nat) : entry M r i = entry (chunk k) r i := by
  rw [← entry_take _ _ hi,h.pre]

theorem row1 (hi : i < width k) (hp : 0 < i) : entry M 1 i = 1 := by
  rw [h.ent hi,chunk,Mlen_e1 hi,if_neg hp.ne']

theorem par1 (hi : i < width k) (hp : 0 < i) : par M 1 i = some 0 := by
  rw [← par_take _ _ _ hi,h.pre]
  exact Mlen_par1 hi hp

theorem zero (hc : Cons M ρ) : ρ.v 0 = z := by
  have hh : 0 < width k := by unfold width; omega
  rw [(hc 0 (hh.trans_le h.size)).2,vRhs,h.ent hh,chunk,Mlen_e1 hh,if_pos rfl]; rfl

theorem kids (hi : i+2 < width k) : children M i = children (chunk k) i := by
  rw [← h.pre,children_take,eq_comm,List.filter_eq_self]
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  apply decide_eq_true
  by_contra hlt
  obtain ⟨_,_,hs⟩ := (par0_spec M).mp hp
  have he := hs (width k-2) (by omega) (by omega)
  have hv := h.past j (by omega) hl
  rw [h.ent (by omega : width k-2 < width k),chunk,Mlen_e0 (by omega),if_neg (by omega)] at he
  unfold width at he; omega

theorem old : isUpg M 1 ≠ true := by
  have hb : isUpg (chunk k) 1 ≠ true := by rw [chunk,ne_eq,Mlen_isUpg]; omega
  rw [← h.pre,ne_eq,isUpg_take M h.size] at hb
  unfold isUpg
  rw [ne_eq,List.any_eq_true]
  rintro ⟨j,hj,hu⟩
  have h' : upg M j = some 1 := by simpa using hu
  apply hb
  refine ⟨j,?_,h'⟩
  have hj' : j < width k := by
    by_contra he
    exact h.safe j (by omega) (List.mem_range.mp hj) h'
  by_contra he
  have hh : entry M 2 j = 1 := by
    rw [h.ent hj',chunk,Mlen_e2 hj',if_neg (by unfold width at *; omega),
      if_neg (by unfold width at *; omega)]
  rw [upg,if_pos (.inr (.inl hh))] at h'; contradiction

theorem upgraded (hi : i < width k) (hp : 4 ≤ i) (hr : (i-1)%3 = 0) :
    isUpg M i = true := by
  unfold isUpg
  rw [List.any_eq_true]
  have ht := h.size
  refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  have he : upg M (i-1) = some i := by
    rw [← upg_take _ (by omega : i-1+1 < width k),h.pre]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
      Mlen_upg_D (show i-1+1 < width k by omega) (by omega) (by omega)
  simp [he]

theorem bumpA (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    col M (i+1) = bump M i := by
  rw [h.col' hi,← bump_take _ (by omega : i < width k),h.pre]
  exact (Mlen_col_eq_bump hi hp rfl).mpr hr

theorem subA (hc : Cons M ρ) (hi : i+2 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    ρ.v i = sf (omega (sumN [one,omega (sumN ((children M (i+1)).map ρ.o))])) := by
  have hl : i < width k := by omega
  have he : entry M 2 i = 1 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg hp.ne',if_neg (by omega)]
  rw [(hc i (hl.trans_le h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_neg one_ne_zero,
    h.par1 hl hp,vOpt,h.zero hc,add_z_left,h.kids hi,chunk,
    Mlen_children_AB (by omega) hp (by omega),List.map_singleton,bumpTerm,if_pos (h.bumpA (i := i) (by omega) hp hr)]

theorem all_bumps (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    ∀ j ∈ children M i, col M j = bump M i := by
  by_cases hh : i+2 < width k
  · rw [h.kids hh,chunk,Mlen_children_AB hi hp (by omega)]
    simpa using h.bumpA hi hp hr
  rw [show i = width k-2 by omega]
  exact h.bumps

theorem topA (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    topped M i = true := by
  rw [topped]
  split
  · rfl
  rename_i he
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp he
  simp only [decide_eq_true_eq]
  apply h.all_bumps hi hp hr
  rw [hl]; simp

theorem empty_arg (ρ : Valn) :
    sumN ((children M 1).map (cnt M ρ 1)) = z := by
  have hw : 1+1 < width k := by unfold width; omega
  have hh : ∀ a ∈ (children M 1).map (cnt M ρ 1), a = z := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [cnt,if_pos (h.all_bumps hw (by omega) rfl _ hi)]
  generalize (children M 1).map (cnt M ρ 1) = L at *
  cases L with
  | nil => rfl
  | cons a l =>
    have he := hh a (by simp)
    rw [he,sumN_cons_zeros rfl]
    exact fun t ht => hh t (by simp [ht])
end Spine

namespace Seed
variable (d : Seed k x)
include d

theorem tower (i : Nat) : omega (tw x (i+1)) = tw x (i+1) := by
    have ht := tw_ge i d.pos
    have he : ¬ tw x (i+1) < E0 :=
      (psi_lt_psi.mpr (.inl ((by decide : z < one).trans ht))).not_gt
    rw [tw,omega_big (tw_ot d.single.1 (i+1)) he]; rfl

variable (h : Spine M k)
include h

theorem outD (hc : Cons M ρ) (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 2)
    {m : Nat} (hv : ρ.v (i+1) = tw x m) :
    ρ.o i = tw x (m+1) := by
  have hl : i < width k := by omega
  have he : entry M 2 i = 0 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg hp.ne',if_pos hr]
  have hu : upg M i = some (i+1) := by
    rw [← upg_take _ hi,h.pre]
    exact Mlen_upg_D hi hp hr
  have hv' : ρ.v i = tw x m := by
    rw [(hc i (hl.trans_le h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_pos rfl,
      h.par1 hl hp,vOpt,h.zero hc,add_z_left,hu]
    simp only [hv]
    have hh : last (tw x m) = tw x m := by
      obtain ⟨a,b,hx⟩ := d.single.2
      rw [hx]; cases m <;> rfl
    rw [hh,sf_ot (tw_ot d.single.1 m)]
  rw [(hc i (hl.trans_le h.size)).1,oRhs,hv',h.kids (i := i) (by unfold width at *; omega),chunk,
    Mlen_children_nil (.inr (.inl ⟨hp,hr⟩)),List.map_nil,sumN_nil]
  exact sf_ot (tw_ot d.single.1 (m+1))

theorem subs (hc : Cons M ρ) (hv : ρ.v (width k-2) = x) :
    ∀ m i, i + 3*m + 2 = width k → 0 < i → ρ.v i = tw x m := by
  intro m
  induction m with
  | zero =>
    intro i hi _
    rw [show i = width k-2 by omega,hv]; rfl
  | succ m ih =>
    intro i hi hp
    have h1 : i+1+1 < width k := by omega
    have ho := tw_ot d.single.1 (m+1)
    have hs : Single (tw x (m+1)) := ⟨ho,tw x m,z,rfl⟩
    rw [h.subA hc (i := i) (by omega) hp (by unfold width at hi; omega),
      h.kids (i := i+1) (by omega),chunk,Mlen_children_AB h1 (by omega) (by unfold width at hi; omega),
      List.map_singleton,d.outD h hc (by omega) (by omega) (by unfold width at hi; omega)
        (ih _ (by omega) (by omega)),sumN_single ho,d.tower,
      sumN_one_cons_gt hs (tw_ge _ d.pos),sumN_single ho,d.tower,sf_ot ho]

theorem argument (hc : Cons M ρ) (hv : ρ.v (width k-2) = x) :
    sumN ((children M 0).map (cnt M ρ 0)) = tw x (k+1) := by
  have hw : 3 ≤ width k := by unfold width; omega
  have h1 : ρ.o 1 = tw x (k+1) := by
    have hj := d.subs h hc hv k 1 (by unfold width; omega) (by decide)
    rw [(hc 1 (lt_of_lt_of_le (by omega : 1 < width k) h.size)).1,oRhs,hj,h.empty_arg]
    exact sf_ot (tw_ot d.single.1 (k+1))
  obtain ⟨l,he,ht⟩ := Mlen_children_0 (show 2 ≤ width k by omega)
  have hr : cnt M ρ 0 1 = ρ.o 1 := by
    have hh : col M 1 ≠ bump M 0 := by
      rw [h.col' (by omega),← bump_take M (by omega : 0 < width k),h.pre]
      exact Mlen_bump_root
    have hu := h.old
    rw [cnt,if_neg hh,if_neg (fun g => hu g.1)]
  rw [h.kids (i := 0) (by omega),chunk,he,
    List.map_cons,hr,h1]
  apply sumN_cons_zeros (tw_ot d.single.1 (k+1))
  intro t ht'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨h4,hb,hm⟩ := ht j hj
  have hu : isUpg M j = true := h.upgraded hb h4 hm
  have ha : j+1 < width k := by unfold width at *; omega
  have hz := h.topA ha (by omega) hm
  simp [cnt,hu,hz]

theorem result (hc : Cons M ρ) (hv : ρ.v (width k-2) = x) :
    ρ.o 0 = F k x := by
  rw [(hc 0 (lt_of_lt_of_le (by unfold width; omega : 0 < width k) h.size)).1,oRhs,h.zero hc,d.argument h hc hv]
  exact sf_ot d.outer

end Seed

theorem len (k : Nat) (M : Mat) : (push k M).length = width k + M.length := by
  simp [push,shift,Graft.len,chunk]

theorem row (k : Nat) (hi : i < M.length) :
    entry (push k M) 0 (width k+i) = entry M 0 i + 3 := by
  have h1 := Graft.glength (P := []) |>.mpr hi
  have h2 := Graft.glength (P := []) |>.mpr h1
  have h3 := Graft.p0 (P := chunk k) h2
  rw [Graft.p0 h1,Graft.p0 hi] at h3
  simpa [push,shift,ix,chunk] using h3

theorem pre (k : Nat) (M : Mat) : (push k M).take (width k) = chunk k := by
  rw [Peel.form,← show (chunk k).length = width k from Mlen_length,List.take_left]

theorem before (hi : i+1 < width k) (M : Mat) :
    children (push k M) i = children (chunk k) i := by
  rw [← pre k M,children_take,eq_comm,List.filter_eq_self]
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  apply decide_eq_true
  by_contra he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  obtain ⟨_,_,hs⟩ := (par0_spec _).mp hp
  have hb := hs (width k-1) (by omega) (by omega)
  rw [len] at hl
  rw [row _ (by omega),← entry_take _ _ (by omega : width k-1 < width k),pre,chunk,
    Mlen_e0 (by omega),if_neg (by unfold width; omega)] at hb
  unfold width at hb; omega

theorem spine (k : Nat) (hs : SInvX M) : Spine (push k M) k := by
  have hw : 3 ≤ width k := by unfold width; omega
  refine ⟨by rw [len]; omega,pre _ _,?_,?_,?_⟩
  · intro j hj hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [len] at hl
    rw [row _ (by omega)]; omega
  · intro j hj hl hu
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [len] at hl
    have hv := Shift.shift (Shift.shift (Shift.base hs))
    have hj' : j < (shift M).length := by simp [shift,Graft.len]; omega
    have h := Shift.upgrade (P := chunk k) hv hj'
    simp only [ix,chunk,Mlen_length] at h
    rw [push,shift,chunk,h] at hu
    simp [ix] at hu
    obtain ⟨_,_,_⟩ := hu
    omega
  have hh : width k-2+1 < width k := by omega
  rw [before hh,chunk,Mlen_children_AB (L := width k) hh (by omega) (by unfold width at *; omega)]
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  rw [← col_take _ hh,← bump_take _ (by omega : width k-2 < width k),pre]
  exact (Mlen_col_eq_bump hh (by omega) rfl).mpr (by unfold width; omega)

theorem kids (k : Nat) (hs : SInvX M) :
    children (push k M) (width k-1) = (roots M).map (width k + ·) := by
  have hw : 3 ≤ width k := by unfold width; omega
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  intro j
  rw [mem_children_iff,len,List.mem_map]
  constructor
  · rintro ⟨hl,hp⟩
    obtain ⟨hh,_,hb⟩ := (par0_spec _).mp hp
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show width k ≤ j by omega)
    have hj : j < M.length := by omega
    have he : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have ht := hb (width k+0) (by omega) (by omega)
      rw [row _ hj,row _ (by omega),hs.e00] at ht; omega
    exact ⟨j,mem_roots.mpr ⟨hj,by rw [col_eq_entries,he,hs.r01 j he,hs.r12 j (hs.r01 j he)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  refine ⟨by omega,(par0_spec _).mpr ⟨by omega,?_,?_⟩⟩
  · rw [row _ hl,e0_of_col he,← entry_take _ _ (by omega : width k-1 < width k),
      pre,chunk,Mlen_e0 (by omega),if_neg (by omega)]
    unfold width; omega
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show width k ≤ i by omega)
  rw [row _ hl,e0_of_col he,row _ (by omega)]; omega

open Stack (Tree)

theorem root_sum (ht : Tree M x) (hc : Cons M ρ) : sumN ((roots M).map ρ.o) = x := by
  obtain ⟨_,_,h⟩ := ht.data
  obtain ⟨r,hr⟩ := rk_std ht.data.1 ht.data.2.1
  have he : (roots M).map ρ.o = summands x := by simpa using h.eq [] ρ r hc hr
  rw [he]; exact eq_of_summands (sumN_dec _ h.single h.dec).2

theorem terminal (ht : Tree M x) (hc : Cons (push k M) ρ) :
    sumN ((children (push k M) (width k-1)).map ρ.o) = x := by
  have hw := Shift.base (Tower.inv ht)
  have he := root_sum ht (Shift.inner hw (Shift.inner (Shift.shift hw)
    (Shift.inner (Shift.shift (Shift.shift hw)) hc)))
  rw [kids k (Tower.inv ht),List.map_map]
  simpa [Graft.inside,ix,chunk,Function.comp_def] using he

theorem subscript (ht : Tree M x) (hc : Cons (push k M) ρ) :
    ρ.v (width k-2) = q x := by
  have h := spine k (Tower.inv ht)
  have hw : 3 ≤ width k := by unfold width; omega
  have hi : width k-2+1 < width k := by omega
  have hl : width k-2 < width k := by omega
  have he : entry (push k M) 2 (width k-2) = 1 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg (by omega),if_neg (by unfold width; omega)]
  rw [(hc _ (hl.trans_le h.size)).2,vRhs,h.row1 hl (by omega),he,if_neg one_ne_zero,
    if_neg one_ne_zero,h.par1 hl (by omega),vOpt,h.zero hc,add_z_left,before hi,chunk,
    Mlen_children_AB hi (by omega) (by unfold width; omega),List.map_singleton,bumpTerm,
    if_pos (h.bumpA hi (by omega) (by unfold width; omega)),show width k-2+1 = width k-1 by omega,
    terminal ht hc]
  have ho := ht.data.2.2.ot
  have hs : sumN [one,omega x] = add one (omega x) := by
    simp [sumN,sf_ot isOT_one,sf_ot (isOT_add isOT_one (isOT_omega ho))]
  rw [hs]; exact sf_ot (q_ot ho)

theorem data (ht : Tree M x) (hl : x < top k)
    (hs : Std (push k M)) (hn : push k M ≠ SRO) :
    (valuation (push k M)).o 0 = F k (q x) ∧ Snoc.arg (push k M) = tw (q x) (k+1) ∧
    evaluate (push k M) = F k (q x) := by
  have hc := consistent hs hn
  have d := q_seed ht.data.2.2.ot hl
  have h := spine k (Tower.inv ht)
  have hv := subscript ht hc
  have he := d.result h hc hv
  have hm := atom hc (Graft.atomic (chunk_atom k)) hs hn (by rw [he]; exact d.outer)
  exact ⟨he,d.argument h hc hv,(hm.value hs hn).trans he⟩

theorem bound (ht : Tree M x) (hl : x < top k) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hs : Std (push k M)) (hn : push k M ≠ SRO) :
    Remaining.At (push k M) := by
  have he := (data ht hl hs hn).2.2
  have ho := ht.data.2.2.ot
  have hc := limit ho hl
  have hm' := Tower.limit_cof ht hm hz
  have hv : Third.Moves M := Peel.move ht.cut.last hm hz
  refine ⟨he.symm ▸ (q_seed ho hl).outer,?_⟩
  intro i
  have hf := fs_ot_lt (q_ot ho) ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  obtain ⟨u,hu,hux,hu'⟩ := q_cofinal ho hl ((z_le x).lt_of_ne hm'.1.symm) hf.1 hf.2
  obtain ⟨j,hj⟩ := fs_cof_omega x ho hm'.2 u hu hux
  have hj' := fs_ot_lt ho ⟨isOT_natT j,by rw [hm'.2]; exact ⟨j,rfl⟩⟩
  have hh : fs x (natT j) < evaluate ht.cut.last.1 := by
    change _ < evaluate M; rw [ht.eval]; exact hj'.2
  obtain ⟨n,hb⟩ := ht.cut.covers _ .refl _ hj'.1 hh
  let l := max (i+2) n
  have he' := Third.push_step k l hv
  have hs' := Std.exp l hs
  have hn' := expand_ne_SRO hs l
  rw [he'] at hs' hn'
  have ht' := ht.child hm l
  have hd := data ht'.1 (ht'.2.trans hl) hs' hn'
  have ho' := ht'.1.data.2.2.ot
  refine ⟨l,le_max_left _ _,?_⟩
  rw [he,he',hd.2.2,Fixed.continuous hc]
  refine ⟨(F_lt k (hu' _ ho' ht'.2 ?_)).le,F_lt k (q_lt ho' ho ht'.2)⟩
  exact (hj.trans_le hb).trans_le (ht'.1.cut.upper (A := trio.step ht.cut.last n)
      (expansion_reach ht.cut.last (show n ≤ l from le_max_right _ _)))

variable {D : trio.State}

theorem earlier (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) (hm : M ≠ [])
    (ih : Earlier D) : Certified M ∧ evaluate M < top k := by
  obtain ⟨N,he,hr,n,hle,hlt⟩ := Peel.earlier hd hz hm
  subst M
  have hb := ih _ hlt
  have he : evaluate N.1 ≤ evaluate (B k (n+1)).1 := hb.cut.upper hle
  rw [value] at he
  exact ⟨ih _ hr,he.trans_lt (seq_lt_top _ _)⟩

theorem certify_push (hd : D.1 = push k M) (ih : Earlier D)
    (ht : Tree M x) (hl : x < top k) (hb : Remaining.At (push k M)) :
    Snoc.Ready D.1 := by
  have hs := D.2
  rw [hd] at hs
  have he := data ht hl hs.1 hs.2
  refine ⟨certify ih ?_ ?_ (hd.symm ▸ hb),?_⟩
  · rw [hd]; exact Graft.atomic (chunk_atom _)
  · rw [hd,he.1]; exact (q_seed ht.data.2.2.ot hl).outer
  · rw [hd,he.2.1]; exact tw_ot (q_ot ht.data.2.2.ot) _

theorem ready (hd : D.1 = push k M) (hz : col M 0 = (0,0,0)) (hm : M ≠ [])
    (hlast : col M (M.length-1) ≠ (0,0,0)) (ih : Earlier D) : Snoc.Ready D.1 := by
  obtain ⟨ht,hl⟩ := earlier hd hz hm ih
  have hs := D.2
  rw [hd] at hs
  exact certify_push hd ih ht hl (bound ht hl hm hlast hs.1 hs.2)

#print axioms data
#print axioms bound
#print axioms ready
end Ytosk.Inverse.Continuity

import Inverse.VaultReturnInnerBranch

/-! # Fixed prefixes and length bounds for nested returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem InnerStart.prefix (hs : standard M) (hv : Prior M)
    (start : InnerStart M x b y t) (le : u ≤ t) (len : q < (kids (M.take (y+u)) y).length) :
    (kids (M.take b) x).take q = (kids (M.take (y+u)) y).take q := by
  have := start.rightLen
  have same := kept_rows hs hv (by omega) len
  obtain ⟨R,eq⟩ := short_cl hs hv (by omega : y+u ≤ y+t) (by omega) y
  have lt : q < (kids (M.take (y+t)) y).length := by
    rw [Divergence.kids,eq,List.length_map,List.length_append]
    rw [Divergence.kids,List.length_map] at len
    omega
  exact (start.common _ lt).trans same

theorem InnerStart.bound (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (start : InnerStart M x b y t)
    (sm : rk true y < rk true n) (ge : (valuation M).v y ≤ (valuation M).v i)
    (front : kids (M.take b) x = B ++ R)
    (last : LastRise M rk y B i k a L P w)
    (rep : InnerReplay M y i a r s) (pos : 0 < u) (le : u ≤ t) (fit : u ≤ s) :
    (kids (M.take (y+u)) y).length ≤ P.length+1 := by
  by_contra! lt
  have := rep.final.size
  have := last.heart.before
  have := start.rightLen
  have sl := last.path.rank.trans_lt sm
  have ol := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans sm)
  have or' := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sl)
  have rw' := rep.prior u pos fit
  have li : P.length+1 < (kids (M.take (i+u)) i).length := by rw [rw',List.length_map];exact lt
  have eq := kept_rows hs hv (by omega) li
  rw [rw',← List.map_take,← start.prefix hs hv le lt] at eq
  obtain ⟨S,es⟩ := (last.path.move last.toVisit).sublist
  obtain ⟨e,U,er,small,_⟩ := last.drop
  rw [er,front,es,List.append_assoc,List.append_assoc,List.singleton_append,
    take_slot (by omega),take_slot (by omega),List.map_append,List.map_cons] at eq
  have ez := (prefix_slot eq (by rw [List.length_map])).2
  exact small.not_ge ((le_sh ol or' ge (last.sorted.1 w (by simp)).1).trans_eq ez.symm)

theorem InnerStart.fixed (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : InnerStart M x b y t)
    (prev : Before M p rk (rk true y)) (sm : rk true y < rk true n)
    (front : kids (M.take b) x = B ++ R)
    (pivotHigh : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) :
    P.map (sh ((valuation M).v y) ((valuation M).v a)) = P := by
  have := start.rightLen
  have := start.size
  have := H.len
  have all := last.path.move last.toVisit
  obtain ⟨S,es⟩ := all.sublist
  have high := pivotHigh w (by rw [es];simp)
  rw [es,List.append_assoc,List.append_assoc,List.singleton_append] at front
  obtain ⟨D,c,F,he,rfl,rfl⟩ := map_split front
  have st := Sibling.take (i:=b) H.std
  have hm : c ∈ CL (M.take b) x := by simp [he]
  obtain ⟨parent,mem⟩ := start.mem
  have ot := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans sm)
  have big : succ ((valuation (M.take b)).v x) < lev ((valuation (M.take b)).o c) := by
    obtain ⟨W,eq,le⟩ := high
    rw [start.same,eq,← add_one_eq_succ ot]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le le)
  obtain ⟨mid,top,_⟩ := high_in_prefix H.std hv safe start.size mem start.zero hm big
  have le := (last.tall ((valuation (M.take b)).o c) (by simp)).2.above
  have hl := (mem_children (cl_mem_children hm)).2
  rw [o_cl_eq (consistent st.1 st.2) (hv _ start.size).1.1 hl,lev_psi] at le
  rw [List.length_take] at hl
  have ha := (h.rank _ last.size).1.trans (all.rank.trans_lt sm)
  have u := h.sub _ last.size ha
  have gt := (last.path.absorbs H h hh prev sm start.bot).2.1.trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' ha)
  have abs := (all.absorbs H h hh prev sm start.bot).2.2
  have take : (M.take p).take b = M.take b := by rw [List.take_take,min_eq_left (by omega)]
  rw [← start.same] at abs gt ⊢
  rw [← take] at he abs gt le ⊢
  have := (mem_children (cl_mem_children hm)).1
  exact fixed_take (Sibling.take H.std) (prior_part hv p) H.pre ht
    (by rw [entry_take M 2 (by omega),start.zero]) (by rw [List.length_take];omega) he
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) u gt abs le


#print axioms InnerStart.bound
#print axioms InnerStart.fixed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

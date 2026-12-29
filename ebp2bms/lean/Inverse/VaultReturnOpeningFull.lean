import Inverse.VaultReturnRankedPath

/-! # The subscript at the newly counted position stays fixed even at full length -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {R : List T}

theorem stable_jump_end (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (hc : c ∈ children M i)
    (hu : upg M (c-1) = some c) (old : c < u) (hl : u < M.length)
    (same : kids M i = kids (M.take u) i ++ R) :
    (valuation (M.take u)).v c = (valuation M).v c := by
  have := H.len
  have := (mem_children hc).1
  have up : u ≤ p := by omega
  refine (stable_jump_full H hv h hh hr hc hu old up (by omega) same).trans ?_
  apply StrictTake.ranked_hidden H h hh hr _ hc hu (by omega)
  intro e he ec
  have child : c ∈ children (M.take p) i := by
    rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
  have early := cl_earlier child he ec
  rw [List.take_take,min_eq_left (by omega)] at early
  obtain ⟨S,es⟩ := short_cl H.std hv old.le hl.le i
  have mem : e ∈ CL (M.take u) i := by rw [es];exact List.mem_append_left _ early
  have eq := same_slots H.std hv hl.le le_rfl
    (by rw [List.take_length];exact same : kids (M.take M.length) i = kids (M.take u) i ++ R) mem
  rw [List.take_length] at eq
  obtain ⟨A,ea⟩ := cl_extend H.std hv hl.le i
  have full : e ∈ CL M i := by rw [ea];exact List.mem_append_left _ mem
  exact ((grow H h hh (by omega : e < p)).1 ((rank_at_child h full).trans hr)).antisymm
    (eq.trans_le (prior_le H.std hv (by omega) up (by omega)))

theorem OpeningPair.full (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (f : OpeningPair M x a y u m)
    (gap : HeartGap M x a r u) (same : kids M a = kids (M.take (a+u)) a ++ R) :
    (valuation M).v (a+m) = (valuation (M.take y)).v (x+m) := by
  have old : a+m < a+u := by have := f.left.old;omega
  have hu := (unseen_child H.std f.child f.high old f.hidden).1
  exact (stable_jump_end H hv h hh hr f.child hu old gap.size same).symm.trans f.index

theorem Opened.first (hs : standard M) (hl : u < M.length) (f : Opened M i c u) :
    ∃ L, CL M c = u::L := by
  obtain ⟨leaf,bot,_⟩ := f.leaf hs hl
  have mem : u ∈ CL M c := List.mem_filter.mpr ⟨leaf,decide_eq_true (counted_zero bot)⟩
  obtain ⟨A,B,eq⟩ := List.append_of_mem mem
  have nil : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm : k ∈ CL M c := by rw [eq];exact List.mem_append_left _ hk
    have lt := (sib_order (cl_sorted _ _) eq).1 _ hk
    have ch : k ∈ children (M.take u) c := by
      rw [children_take,List.mem_filter];exact ⟨cl_mem_children hm,decide_eq_true lt⟩
    have e := bump_of_topped (Sibling.take hs) ch (f.change hs hl).1
    rw [col_take _ lt,bump_take _ f.old] at e
    exact (show Counted M c k from of_decide_eq_true (List.mem_filter.mp hm).2).1 e
  exact ⟨B,by rwa [nil,List.nil_append] at eq⟩


#print axioms OpeningPair.full
#print axioms Opened.first
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

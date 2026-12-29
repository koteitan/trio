import Inverse.VaultReturnInnerMaps

/-! # Equality of indices across the four nested prefixes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem InnerSlot.children (slot : InnerSlot M x b y i k a u m E) :
    x+m ∈ children M x ∧ y+m ∈ children M y ∧ TNB M (x+m) := by
  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨C,ec⟩ := slot.peer
  have mem : x+m ∈ CL (M.take (x+u)) x := by simp [ea]
  have ch := cl_mem_children mem
  have ch' := cl_mem_children (show y+m ∈ CL (M.take (y+u)) y by simp [ec])
  have hp := (mem_children_iff.mp ch).2
  rw [children_take,List.mem_filter] at ch ch'
  refine ⟨ch.1,ch'.1,(nb_cut (of_decide_eq_true ch.2)).mp ?_⟩
  intro j h
  rw [hp] at h
  cases h
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1

theorem InnerSlot.stable (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : InnerWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (al : a+u < M.length) (slot : InnerSlot M x b y i k a u m E)
    (hn : CL (M.take (a+u)) (a+m) ≠ []) :
    StableSlot M x b i k a u m ∧
    (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m) := by
  have := slot.inside
  have := slot.pos
  have := v.long
  have := last.heart.before
  have := start.len
  have := start.before
  have := start.rightLen
  have hy : y < M.length := by omega
  have hl := start.size
  have il : i+u < M.length := by omega
  have path := last.path.move last.toVisit
  have sm := last.path.rank.trans_lt small
  have hr := last.smaller.trans sm
  have chi := cl_mem_children slot.first
  have cha := cl_mem_children slot.second
  have ci := (mem_children chi).2
  have ca := (mem_children cha).2
  have ri := (rank_at_child h slot.first).trans sm
  have ra := (rank_at_child h slot.second).trans hr
  have st := Sibling.take (i:=b) H.std
  have xl : x+m < (M.take (b)).length := by rw [List.length_take];omega
  have left := slot.term.trans (o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 xl)
  have above := slot.tall.above
  rw [left,lev_psi] at above
  have sub := lev_le_of_le slot.sub
  rw [left,(output h hh ci ri).1,lev_psi,lev_psi] at sub
  have low := lev_le_of_le slot.low
  have high := lev_le_of_le slot.high
  have old := Sibling.take (i:=a+u) H.std
  rw [left,o_cl_eq (consistent old.1 old.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),← index_fixed H.std hv al.le hn,lev_psi,lev_psi] at low
  rw [left,(output h hh ca ra).1,lev_psi,lev_psi] at high

  obtain ⟨src,dst⟩ := v.maps H.std hv h small start.toInnerStart len last v.long le_rfl
  obtain ⟨_,δ,ed,map⟩ := dst
  have nn : CL (M.take (x+u)) (x+m) ≠ [] := by
    intro nil
    have e := map.cl (y+m) (by omega) (by rw [List.length_take];omega)
    have f := (start.rows _ v.long len).keys (x+m) (by omega) (by omega)
    rw [show x+m+(y-x) = y+m by omega,nil,List.map_nil] at f
    rw [show y+m+δ = a+m by omega,f,List.map_nil] at e
    exact hn e
  have short := (index_fixed H.std hv (by omega) nn).symm.trans
    (index_fixed H.std hv hl.le (by
      obtain ⟨R,er⟩ := short_cl H.std hv (by omega : x+u ≤ b) hl.le (x+m)
      simp [er,nn]))
  have pair := (start.bound _ v.long len (x+m) (by omega) (by omega) slot.children.2.2).2.2
  rw [show x+m+(y-x) = y+m by omega,short] at pair
  have peer := pair.2.antisymm pair.1
  have base := h.sub _ hy ((h.rank _ hy).1.trans small)
  have hi := last.heart.before.trans last.size
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have le := (last.path.absorbs H h hh prev small start.bot).2.1
  have lv := (le.trans last.ge).trans_lt above
  have ch := slot.children.2.1
  have mid := (start.right.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have guard := le1_par1_up (le1_self (by omega)) hp (mem_children ch).2
  obtain ⟨_,q,eq,link⟩ := src
  have src' := (link.high (y+m) (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega) (by omega)).mpr guard)).2
  rw [show y+m+q=i+m by omega,peer] at src'
  have bound := (le_shf_self base ot le ((hv _ hl).1.1.ot_v _ xl) lv.le).trans_eq src'.symm
  have later := (prior_v_le H.std hv (by omega : i+m < i+u) (by have := H.len;omega : i+u ≤ p)
    (by have := H.len;omega)).trans ((grow H h hh (by have := H.len;omega : i+m < p)).2
      ((h.rank _ ci).1.trans ri))
  have same := sub.antisymm (bound.trans later)
  refine ⟨⟨nn,hn,short,same,low.antisymm high,above,slot.before.lt_of_ne ?_⟩,peer⟩
  intro e
  exact above.ne (last.value.trans (by rwa [← e]))




#print axioms InnerSlot.stable
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

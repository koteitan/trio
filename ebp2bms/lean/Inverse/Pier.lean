import Inverse.BeaconCut
/-! # A first positive-index child under a marker -/
namespace Ytosk.Inverse.Pier
open T Levels Forest Mountain Relation Graft
open Groups (liftBy lift_shift Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open BMRank (rank)
variable {k n : Nat} {D E : trio.State} {L S : Cargo} {P M Q : Mat} {x b y t : T}

def tailM : Mat := [(1,1,0),(2,2,1),(3,1,0)]
def limit (P : Mat) := Badge.ext P (3,1,0)
def endArg := upper (Om one)
def val (b x : T) := wrap b (node 0 (upper x))
def ceiling (b : T) := val b (Om one)

structure Start (P : Mat) (b : T) : Prop extends After.Base P b where
  large : endArg ≤ b
  sorted : Low.Large P endArg

theorem Start.ot (h : Start P b) : isOT (ceiling b) = true := by
  have hb := h.seed.tree.data.2.2.ot
  have hh : isOT (app b (node 0 endArg)) = true := by
    apply isOT_app_of (isOT_arg hb) (by decide)
    rw [← h.eq];exact h.sorted
  refine isOT_psi_iff.mpr ⟨rfl,hh,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hb _ hq).trans_le (le_app_self _ _)
  have hx : ∀ g ∈ comps z (node 0 endArg), g ≤ endArg := by decide
  exact ((hx _ hq).trans h.large).trans_lt (lt_app_of (by decide : node 0 endArg ≠ z))

theorem form (P : Mat) : limit P = P ++ tailM := by
  simp [limit,Badge.ext,Badge.base,Badge.pair,Badge.marked,tailM]

theorem layout : Badge.Layout 1 tailM := by
  refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
  intro i hi
  change i < 3 at hi
  interval_cases i <;> decide

section
variable (ha : Atomic P) (hs : standard (limit P))

theorem len (P : Mat) : (limit P).length = P.length+3 := by rw [form,List.length_append];rfl
theorem cols (P : Mat) :
    col (limit P) P.length = (1,1,0) ∧ col (limit P) (P.length+1) = (2,2,1) ∧
    col (limit P) (P.length+2) = (3,1,0) := by
  rw [form]
  exact ⟨Blocks.col_right P tailM 0,Blocks.col_right P tailM 1,Blocks.col_right P tailM 2⟩

include ha hs

theorem parents :
    par (limit P) 0 P.length = some 0 ∧ par (limit P) 1 P.length = some 0 ∧
    par (limit P) 0 (P.length+1) = some P.length ∧ par (limit P) 1 (P.length+1) = some P.length ∧
    par (limit P) 0 (P.length+2) = some (P.length+1) ∧ par (limit P) 1 (P.length+2) = some 0 := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨h1,h2,h3⟩ := cols P
  have hp := (Seat.start hi ha (by rw [form,List.take_left])).parent (e0_of_col h1)
  have hh := hi.r01 _ hi.e00
  have h12 : par (limit P) 0 (P.length+1) = some P.length := Badge.parent _ _
  have h23 : par (limit P) 0 (P.length+2) = some (P.length+1) := by
    rw [← Badge.len];exact Badge.after_three rfl
  refine ⟨hp,by rw [par,hp,climb,if_pos (by rw [hh,e1_of_col h1];decide)],h12,
    by rw [par,h12,climb,if_pos (by rw [e1_of_col h1,e1_of_col h2];decide)],h23,?_⟩
  rw [par,h23,climb,if_neg (by rw [e1_of_col h2,e1_of_col h3];decide),
    h12,climb,if_neg (by rw [e1_of_col h1,e1_of_col h3];decide),hp]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr ha.1).ne'
  rw [hj] at h3 ⊢
  rw [climb,if_pos (by rw [hh,e1_of_col h3];decide)]

theorem none (j : Nat) (hj : P.length ≤ j) (hl : j < (limit P).length) : upg (limit P) j = .none := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨h1,h2,h3⟩ := cols P
  have hx := len P
  rcases show j = P.length ∨ j = P.length+1 ∨ j = P.length+2 by omega with rfl|rfl|rfl
  · have hp := Seat.start hi ha (by rw [form,List.take_left])
    rw [Option.eq_none_iff_forall_ne_some]
    intro k hk
    obtain ⟨_,_,_,hc,hu⟩ := upg_spec hk
    rcases hu with rfl|⟨hv,_⟩
    · have := e1_of_col hc;rw [e1_of_col h1,e1_of_col h2] at this;omega
    have := e2_of_col hc;rw [(hp.child hi hl h1).clean _ hv] at this;omega
  · rw [upg,if_pos (.inr (.inl (e2_of_col h2)))]
  rw [upg,if_pos (.inr (.inr hx.symm))]

theorem boundary : Boundary (limit P) P.length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  rw [form] at hi ⊢
  apply Badge.protect ha layout hi (by decide)
  intro j k hj hl hu
  rw [← form] at hl hu
  rw [none ha hs _ hj hl] at hu;contradiction

theorem kids :
    children (limit P) 0 = children P 0 ++ [P.length] ∧
    children (limit P) P.length = [P.length+1] ∧
    children (limit P) (P.length+1) = [P.length+2] ∧
    children (limit P) (P.length+2) = [] := by
  obtain ⟨h1,_,h2,_,h3,_⟩ := parents ha hs
  have hh := List.length_pos_iff.mpr ha.1
  have hl := len P
  refine ⟨?_,?_,?_,?_⟩
  · apply children_eq_of (List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
      fun a h b hb => (List.mem_singleton.mp hb).symm ▸ (mem_children h).2⟩)
    intro j
    rw [List.mem_append,List.mem_singleton,mem_children_iff]
    by_cases hj : j < P.length
    · rw [← par_take _ _ _ hj,form,List.take_left]
      simp [hj,hj.ne]; omega
    by_cases hj' : j < (limit P).length
    · rcases show j = P.length ∨ j = P.length+1 ∨ j = P.length+2 by omega with rfl|rfl|rfl
      · simp [h1,show P.length < (limit P).length by omega]
      · simp [h2,hh.ne']
      simp [h3]
    simp [hj,hj',show j ≠ P.length by omega]
  · apply children_eq_of (by simp)
    intro j
    rw [List.mem_singleton]
    constructor
    · intro hj
      have := par_lt _ _ _ _ hj.2
      rcases show j = P.length+1 ∨ j = P.length+2 by omega with rfl|rfl
      · rfl
      rw [h3] at hj;simp at hj
    rintro rfl
    exact ⟨by omega,h2⟩
  · apply children_eq_of (by simp)
    intro j
    rw [List.mem_singleton]
    constructor
    · intro hj
      have := par_lt _ _ _ _ hj.2;omega
    rintro rfl
    exact ⟨by omega,h3⟩
  apply children_eq_of (by simp)
  intro i; simp only [List.not_mem_nil,iff_false]
  intro hj; have := par_lt _ _ _ _ hj.2; omega


theorem value {ρ : Valn} (hc : Cons (limit P) ρ) :
    cnt (limit P) ρ 0 P.length = node 0 endArg := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P
  obtain ⟨h1,h2,h3⟩ := cols P
  obtain ⟨_,hp,_,hp',_,hp''⟩ := parents ha hs
  obtain ⟨_,hk,hk',hk''⟩ := kids ha hs
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (limit P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  obtain ⟨ho',hv'⟩ := hc (P.length+1) (by omega)
  obtain ⟨ho'',hv''⟩ := hc (P.length+2) (by omega)
  rw [vRhs,e1_of_col h1,e2_of_col h1,if_neg (by decide),if_pos rfl,
    hp,vOpt,hroot,none ha hs _ (by omega) (by omega)] at hv
  rw [vRhs,e1_of_col h3,e2_of_col h3,if_neg (by decide),if_pos rfl,
    hp'',vOpt,hroot,none ha hs _ (by omega) (by omega)] at hv''
  rw [vRhs,e1_of_col h2,e2_of_col h2,if_neg (by decide),if_neg (by decide),hp',vOpt,hv,
    hk',List.map_singleton,bumpTerm,if_neg (by rw [h3,bump,e1_of_col h2];simp)] at hv'
  have ht : topped (limit P) (P.length+1) = false := by
    simp [topped,hk',h3,bump,e1_of_col h2]
  rw [Lift.clean (e2_of_col h1),ho,oRhs,hv,hk,List.map_singleton,
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk''];rfl

end

theorem data (h : Start P b) (hs : standard (limit P)) :
    Roots (limit P) (ceiling b) ∧ Snoc.arg (limit P) = app b (node 0 endArg) := by
  have ha : Atomic (limit P) := by rw [form];exact layout.atomic h.seed.atomic
  have he := prefix_terms (boundary h.seed.atomic hs) (by rw [form,List.take_left])
    hs.1 hs.2 h.seed.tree.data.1 h.seed.tree.data.2.1
  have hv : Snoc.arg (limit P) = app b (node 0 endArg) := by
    unfold Snoc.arg
    rw [(kids h.seed.atomic hs).1,List.map_append,he,List.map_singleton,
      value h.seed.atomic hs (consistent hs.1 hs.2),← h.eq]
    exact fold (isOT_app_of h.seed.argOT (by decide : isOT (node 0 endArg) = true) h.sorted)
  refine ⟨?_,hv⟩
  have hx := Snoc.root_formula ha hs.1 hs.2 (by rw [hv];exact isOT_arg h.ot)
  have ht := sp_fold _ _ h.ot
  rw [sp_eq_spArg] at ht
  rw [hv,spArg_app,← h.eq,h.seed.normal,endArg,(psi.inj ht).2.1] at hx
  change (valuation (limit P)).o 0 = ceiling b at hx
  rw [← hx]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hx];exact h.ot)

theorem expand_cap {A : Mat} {d : Nat} (h : par (cap A d) 1 A.length = some 0)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) n = (List.range n).flatMap (fun j =>
      A.map (fun c => (c.1+j*d,c.2))) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hlen : (cap A d).length = A.length+1 := by simp [cap]
  have hl := par_lt _ _ _ _ h
  have hc : col (cap A d) A.length = (d,1,0) := Blocks.col_right _ [(d,1,0)] 0
  have he : (cap A d).length - 1 = A.length := by omega
  have ht : TRIO.srow (cap A d) ((cap A d).length - 1) = 1 := by rw [he,cap,Sibling.row]; rfl
  have hx : par (cap A d) (TRIO.srow (cap A d) ((cap A d).length - 1)) ((cap A d).length - 1) =
      some 0 := by rw [ht,he]; exact h
  rw [expand_eq_gexp _ n (by omega) (fun e => by
    have := e.2.1; rw [he,← entry_eq,e1_of_col hc] at this; contradiction) hx, ht,he]
  have hg (k : Nat) : TRIO.gcopy (cap A d) 0 A.length d 0 k =
      A.map (fun c => (c.1+k*d,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < A.length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (cap A d) j = A[j] := by
      rw [← col_take _ hl,cap,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k*d,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col hc,TRIO.gexp,TRIO.gcopies,hg]

theorem cap_step {A : Mat} {d : Nat} (h : par (cap A d) 1 A.length = some 0)
    (hs : standard (cap A d)) (n : Nat) :
    expand (cap A d) (n+1) = A ++ liftBy d (expand (cap A d) n) := by
  rw [expand_cap h hs,expand_cap h hs,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map,lift_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

#print axioms data
end Ytosk.Inverse.Pier

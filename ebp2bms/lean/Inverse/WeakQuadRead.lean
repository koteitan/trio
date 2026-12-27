import Inverse.WeakTrain

/-! # A final (300) upgrades the preceding (320) through (221) -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


def block : Mat := [(1,1,0),(2,2,1),(3,2,0),(3,0,0)]
def limit (P : Mat) := P ++ block
theorem form (P : Mat) : limit P = Alternating.limit P ++ [(3,0,0)] := by
  rw [Alternating.form,List.append_assoc];rfl

theorem len (P : Mat) : (limit P).length = P.length+4 := by
  rw [limit,List.length_append];rfl

theorem cols (P : Mat) : col (limit P) P.length = (1,1,0) ∧
    col (limit P) (P.length+1) = (2,2,1) ∧ col (limit P) (P.length+2) = (3,2,0) ∧
    col (limit P) (P.length+3) = (3,0,0) :=
  ⟨Blocks.col_right P block 0,Blocks.col_right P block 1,
    Blocks.col_right P block 2,Blocks.col_right P block 3⟩

theorem last (P : Mat) : par (limit P) 0 (P.length+3) = some (P.length+1) := by
  obtain ⟨_,h2,h3,h4⟩ := cols P
  rw [par0_spec,e0_of_col h2,e0_of_col h4]
  exact ⟨by omega,by decide,fun i hi hj => by rw [show i = P.length+2 by omega,e0_of_col h3]⟩

section
variable (ha : Atomic P) (hs : standard (limit P))
include ha hs

omit ha in
theorem before : standard (Alternating.limit P) := by
  have ht := Sibling.take (i := (Alternating.limit P).length) hs
  rw [form,List.take_left] at ht
  exact ht

theorem parents :
    par (limit P) 0 P.length = some 0 ∧ par (limit P) 1 P.length = some 0 ∧
    par (limit P) 0 (P.length+1) = some P.length ∧ par (limit P) 1 (P.length+1) = some P.length ∧
    par (limit P) 0 (P.length+2) = some (P.length+1) ∧ par (limit P) 1 (P.length+2) = some P.length := by
  have he (i r : Nat) (hl : i < P.length+3) : par (limit P) r i = par (Alternating.limit P) r i := by
    rw [← par_take _ _ _ (by rw [Alternating.len];exact hl : i < (Alternating.limit P).length),
      form,List.take_left]
  simp only [he _ _ (by omega : P.length < P.length+3),he _ _ (by omega : P.length+1 < P.length+3),
    he _ _ (by omega : P.length+2 < P.length+3)]
  exact Alternating.parents ha (before hs)

theorem upgrades :
    upg (limit P) P.length = none ∧ upg (limit P) (P.length+1) = none ∧
    upg (limit P) (P.length+2) = some (P.length+1) ∧ upg (limit P) (P.length+3) = none := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨h1,h2,h3,h4⟩ := cols P
  have hx := len P
  obtain ⟨_,_,_,hp',hq,hp''⟩ := parents ha hs
  refine ⟨?_,?_,?_,?_⟩
  · have hp := Seat.start hi ha (show (limit P).take P.length = P by rw [limit,List.take_left])
    rw [Option.eq_none_iff_forall_ne_some]
    intro k hk
    obtain ⟨_,_,_,hc,hu⟩ := upg_spec hk
    rcases hu with rfl|⟨hv,_⟩
    · have := e1_of_col hc;rw [e1_of_col h1,e1_of_col h2] at this;omega
    have := e2_of_col hc;rw [(hp.child hi (by omega) h1).clean _ hv] at this;omega
  · rw [upg,if_pos (.inr (.inl (e2_of_col h2)))]
  · rw [upg,if_neg (by rw [e1_of_col h3,e2_of_col h3];omega),hp'']
    simp [h4,e0_of_col h1,e1_of_col h3,e2_of_col h1,hq,climb,hp',h2,e0_of_col h2,e0_of_col h4]
  rw [upg,if_pos (.inl (e1_of_col h4))]

theorem boundary : Boundary (limit P) P.length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have lay : Badge.Layout 1 block := by
    refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
    intro i hi
    change i < 4 at hi
    interval_cases i <;> decide
  apply Badge.protect ha lay hi (by decide)
  intro j k hj hl hu
  change j < (limit P).length at hl
  change upg (limit P) j = some k at hu
  rw [len] at hl
  obtain ⟨u,v,w,x⟩ := upgrades ha hs
  rcases show j = P.length ∨ j = P.length+1 ∨ j = P.length+2 ∨ j = P.length+3 by omega with
    rfl|rfl|rfl|rfl
  · rw [u] at hu;contradiction
  · rw [v] at hu;contradiction
  · rw [w] at hu;exact (Option.some.inj hu) ▸ Nat.le_succ _
  rw [x] at hu;contradiction


theorem kids :
    children (limit P) 0 = children P 0 ++ [P.length] ∧
    children (limit P) P.length = [P.length+1] ∧
    children (limit P) (P.length+1) = [P.length+2,P.length+3] ∧
    children (limit P) (P.length+2) = [] ∧ children (limit P) (P.length+3) = [] := by
  have hx := len P
  have ht : (limit P).take (P.length+3) = Alternating.limit P := by
    rw [← Alternating.len,form,List.take_left]
  have he (i : Nat) (hi : P.length+1 ≠ i) :
      children (limit P) i = children (Alternating.limit P) i := by
    apply children_eq_of (children_sorted _ _)
    intro j
    rw [mem_children_iff,Alternating.len]
    by_cases hj : j < P.length+3
    · rw [← par_take _ _ _ hj,ht];simp [hj,show j < (limit P).length by omega]
    by_cases hu : j = P.length+3
    · rw [hu,last];simp [hi]
    simp [hj,show ¬ j < (limit P).length by omega]
  have hy := children_split_x (show P.length+3+1 = (limit P).length by omega)
    (mem_children_iff.mpr ⟨by omega,last P⟩)
  rw [← children_take,ht] at hy
  obtain ⟨h0,h1,h2,h3⟩ := Alternating.kids ha (before hs)
  rw [he 0 (by omega),he P.length (by omega),he (P.length+2) (by omega),hy,
    children_last_nil (by omega : P.length+3+1 = (limit P).length),h0,h1,h2,h3]
  simp

theorem value (hc : Cons (limit P) ρ) : cnt (limit P) ρ 0 P.length = part threshold := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P
  obtain ⟨h1,h2,h3,h4⟩ := cols P
  obtain ⟨_,hp,_,hp',_,hp''⟩ := parents ha hs
  obtain ⟨_,hk,hk',hk'',hk3⟩ := kids ha hs
  obtain ⟨hu,_,hu',_⟩ := upgrades ha hs
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (limit P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  obtain ⟨ho',hv'⟩ := hc (P.length+1) (by omega)
  obtain ⟨ho'',hv''⟩ := hc (P.length+2) (by omega)
  obtain ⟨ho3,hv3⟩ := hc (P.length+3) (by omega)
  rw [vRhs,e1_of_col h1,e2_of_col h1,if_neg (by decide),if_pos rfl,hp,vOpt,hroot,hu] at hv
  rw [vRhs,e1_of_col h2,e2_of_col h2,if_neg (by decide),if_neg (by decide),hp',vOpt,hv,
    hk',List.map_cons,List.map_singleton,bumpTerm,if_neg (by rw [h3,bump,e1_of_col h2];simp),
    bumpTerm,if_neg (by rw [h4,bump,e1_of_col h2];simp)] at hv'
  rw [vRhs,e1_of_col h3,e2_of_col h3,if_neg (by decide),if_pos rfl,
    hp'',vOpt,hv,hu'] at hv''
  simp only [hv'] at hv''
  rw [vRhs,if_pos (e1_of_col h4)] at hv3
  have ht : topped (limit P) (P.length+1) = false := by
    simp [topped,hk',h4,bump,e1_of_col h2]
  rw [Lift.clean (e2_of_col h1),ho,oRhs,hv,hk,List.map_singleton,
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_cons,List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk'',
    Lift.clean (e2_of_col h4),ho3,oRhs,hv3,hk3]
  rfl

end

theorem raw (s : Base P b) (h : Low.Large P threshold) (hs : standard (limit P)) :
    Snoc.arg (limit P) = app (Snoc.arg P) (part threshold) := by
  have he := prefix_terms (boundary s.atomic hs) (show (limit P).take P.length = P from List.take_left)
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [(kids s.atomic hs).1,List.map_append,he,List.map_singleton,
    value s.atomic hs (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (part threshold) = true)) h)

#print axioms raw
end Quad
end Ytosk.Inverse.Weak


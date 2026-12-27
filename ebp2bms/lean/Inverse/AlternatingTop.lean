import Inverse.Alternating

/-! # The value and fundamental sequence bounds for a final (110)(221)(320) -/
namespace Ytosk.Inverse.Alternating
open T Levels Forest Graft
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (omega_psi omega_ot)
open Mountain (upper row box weight Cargo)
open Badge (pair marked)
open Nested (Reading Small Fleet)
variable {P M : Mat} {b x : T} {n d : Nat}

def tailM : Mat := [(1,1,0),(2,2,1),(3,2,0)]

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
    col (limit P) (P.length+2) = (3,2,0) := by
  rw [form]
  exact ⟨Blocks.col_right P tailM 0,Blocks.col_right P tailM 1,Blocks.col_right P tailM 2⟩

include ha hs

theorem parents :
    par (limit P) 0 P.length = some 0 ∧ par (limit P) 1 P.length = some 0 ∧
    par (limit P) 0 (P.length+1) = some P.length ∧ par (limit P) 1 (P.length+1) = some P.length ∧
    par (limit P) 0 (P.length+2) = some (P.length+1) ∧ par (limit P) 1 (P.length+2) = some P.length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨h1,h2,h3⟩ := cols P
  have hp := (Seat.start hi ha (by rw [form,List.take_left])).parent (e0_of_col h1)
  have hh := hi.r01 _ hi.e00
  have h12 : par (limit P) 0 (P.length+1) = some P.length := Badge.parent _ _
  have h23 : par (limit P) 0 (P.length+2) = some (P.length+1) := by
    rw [← Badge.len];exact Badge.after_three rfl
  refine ⟨hp,by rw [par,hp,climb,if_pos (by rw [hh,e1_of_col h1];decide)],h12,
    by rw [par,h12,climb,if_pos (by rw [e1_of_col h1,e1_of_col h2];decide)],h23,?_⟩
  rw [← Badge.len]
  exact Badge.high_parent rfl rfl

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
  have he (i : Nat) : children (limit P) i = children (Pier.limit P) i := by
    apply children_eq_of (children_sorted _ _)
    intro j
    rw [mem_children_iff,len,Pier.len]
    refine and_congr_right fun hj => ?_
    rcases lt_or_ge j (P.length+2) with hl|hl
    · have ht (c : Nat × Nat × Nat) : par (Badge.ext P c) 0 j = par (Badge.base P) 0 j := by
        rw [← par_take _ _ _ (by rw [Badge.len];exact hl : j < (Badge.base P).length),Badge.ext,List.take_left]
      rw [limit,Pier.limit,ht,ht]
    rw [show j = (Badge.base P).length by rw [Badge.len];omega,limit,Pier.limit,
      Badge.after_three rfl,Badge.after_three rfl]
  simp only [he]
  exact Pier.kids ha (Badge.middle hs)

theorem value {ρ : Valn} (hc : Cons (limit P) ρ) :
    cnt (limit P) ρ 0 P.length = node 0 apex := by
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
    hp'',vOpt,hv,none ha hs _ (by omega) (by omega)] at hv''
  rw [vRhs,e1_of_col h2,e2_of_col h2,if_neg (by decide),if_neg (by decide),hp',vOpt,hv,
    hk',List.map_singleton,bumpTerm,if_neg (by rw [h3,bump,e1_of_col h2];simp)] at hv'
  have ht : topped (limit P) (P.length+1) = false := by
    simp [topped,hk',h3,bump,e1_of_col h2]
  rw [Lift.clean (e2_of_col h1),ho,oRhs,hv,hk,List.map_singleton,
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk''];rfl

end


theorem data (h : Start P b) (hs : standard (limit P)) :
    Atomic (limit P) ∧ isOT (Snoc.arg (limit P)) = true ∧
    Roots (limit P) (ceiling b) ∧ (valuation (limit P)).o 0 = ceiling b := by
  have ha : Atomic (limit P) := by rw [form];exact layout.atomic h.seed.atomic
  have he := prefix_terms (boundary h.seed.atomic hs) (by rw [form,List.take_left])
    hs.1 hs.2 h.seed.tree.data.1 h.seed.tree.data.2.1
  have ho := h.args (by decide : isOT (node 0 apex) = true) le_rfl
  have hv : Snoc.arg (limit P) = app b (node 0 apex) := by
    unfold Snoc.arg
    rw [(kids h.seed.atomic hs).1,List.map_append,he,List.map_singleton,
      value h.seed.atomic hs (consistent hs.1 hs.2),h.eq.symm]
    rw [← h.eq] at ho;exact fold ho
  exact ⟨ha,hv.symm ▸ ho,h.eval hs ha hv (by decide) le_rfl h.ot⟩

theorem bounds (h : Start P b) (hs : standard (limit P)) : Remaining.At (limit P) := by
  have he := (data h hs).2.2.1.value hs.1 hs.2
  rw [Remaining.At,he]
  refine ⟨h.ot,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [child_value h hs]
  exact ⟨(fs_mono b n).le,(omega_ot h.ot (cof_ceiling b) _).2⟩

theorem ready (h : Start P b) {D : trio.State} (he : D.1 = limit P) (ih : Earlier D) :
    Snoc.Ready D.1 := by
  have hs : standard (limit P) := he ▸ D.2
  obtain ⟨ha,ho,_,hv⟩ := data h hs
  refine ⟨certify ih (he.symm ▸ ha) (by rw [he,hv];exact h.ot) (he.symm ▸ bounds h hs),he.symm ▸ ho⟩


theorem start : Start Beacon.summit.1 Pier.endArg := by
  refine ⟨PierCut.start.toBase,?_,.inl rfl⟩
  change ∀ q ∈ [Pier.endArg], node 0 apex ≤ q
  intro q hq;rw [List.mem_singleton.mp hq];decide

def summit : trio.State := ⟨limit Beacon.summit.1,by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 4 (by decide)
  have h2 := std_take (Std.exp 2 h1) 4 (by decide)
  have h3 := std_take (Std.exp 2 h2) 4 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  have h7 := std_take (Std.exp 2 h6) 4 (by decide)
  exact ⟨std_take (Std.exp 2 h7) 6 (by decide),by decide⟩⟩

theorem summit_eq : summit.1 = [(0,0,0),(1,1,1),(2,1,0),(1,1,0),(2,2,1),(3,2,0)] := by decide
theorem summit_eval : evaluate summit.1 = psi z apex z :=
  (data start summit.2).2.2.1.value summit.2.1 summit.2.2

theorem summit_child (n : Nat) :
    evaluate (expand summit.1 (n+2)) = psi z (upper (tower (n+1))) z := by
  change evaluate (expand (limit Beacon.summit.1) (n+2)) = _
  rw [child_value start summit.2,fs_ceiling,if_pos endArg_lt]

theorem summit_bounds : Remaining.At summit.1 := bounds start summit.2

theorem summit_lt (h : Gaps.High P) (hp : Gaps.Higher P) : TRIO.seqlex summit.1 P := by
  have hs : standard P := ⟨h.base.seed.tree.data.1,h.base.seed.tree.data.2.1⟩
  have hh : col P 0 = (0,0,0) := Principal.head ⟨_,hs⟩
  have hf := h.front
  obtain ⟨hn,hc⟩ := hp
  rw [summit_eq]
  rcases P with _|⟨a,_|⟨b,_|⟨c,Q⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hn <;> try omega
  change a = _ at hh
  change b = _ at hf
  change c = _ at hc
  subst a b c
  simp [TRIO.seqlex,TRIO.collt]

theorem high_start (h : Gaps.High P) (hp : Gaps.Higher P) : Start P (Snoc.arg P) := by
  let D : trio.State := ⟨P,h.base.seed.tree.data.1,h.base.seed.tree.data.2.1⟩
  have hh : BMRank.rank summit < BMRank.rank D := Peel.lex.mpr (summit_lt h hp)
  have ht := h.base.seed.tree.path D rfl (BMRank.rank_lt_iff.mp hh).to_reflTransGen
  rw [summit_eval] at ht
  have hv := (Woods.tree_lt (D := summit) (E := D) ht h.base.seed.tree).mp hh
  exact ⟨⟨h.base.seed,rfl⟩,h.big _,.inr ((psi_lt_psi_z_iff.mp hv).resolve_left (lt_irrefl _)).2.le⟩

theorem high_bounds (h : Gaps.High P) (hp : Gaps.Higher P) : Remaining.At (limit P) :=
  bounds (high_start h hp) (Badge.upper
    (Badge.lift_three h.base.seed.atomic h.size h.front h.ext hp.1 hp.2))

#print axioms child_value
#print axioms bounds
#print axioms ready
#print axioms summit_child
#print axioms summit_bounds
#print axioms high_bounds
end Ytosk.Inverse.Alternating

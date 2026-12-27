import Inverse.VaultFreeEdge

/-! # Evaluating horizontal copies at any clean boundary -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

include d
theorem blank (he : N = P ++ row L [] n) (ht : Tree [] x) (hc : Cons N ρ)
    (ha : Atomic N) (hp : 0 < P.length) (h₀ : col N 0 = (0,0,0)) (hv : ρ.v 0 = z)
    (hn : ∀ i, P.length ≤ i → i < N.length → par N 1 i = some 0 → isUpg N i ≠ true) :
    (list N 0 P.length N.length).map (cnt N ρ 0) = List.replicate n (psi (unit L) x z) := by
  have hx : x = z := ht.eval.symm
  subst x
  induction n generalizing P with
  | zero =>
    have h : N.length = P.length := by rw [he];simp [row]
    have hh : list N 0 P.length N.length = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by intro i hi;have := (mem.mp hi).2;omega)
    rw [hh];rfl
  | succ n ih =>
    rw [row_succ,← List.append_assoc] at he
    have g := zone he d ht hc
    have hr : (P++block L []).length = P.length+1+(pieces L).length := by rw [len,size];rfl
    have h₁ : P.length < (P++block L []).length := by omega
    have hl : P.length < N.length := h₁.trans_le (by rw [he];simp)
    have hq := g.tag
    have hpar : par N 0 P.length = some 0 :=
      (par0_spec _).mpr ⟨hp,by rw [e0_of_col hq,e0_of_col h₀];decide,
        fun i hi hi' => by rw [e0_of_col hq];exact ha.2 i hi (hi'.trans hl)⟩
    have hu : par N 1 P.length = some 0 := by
      rw [par,hpar,climb,if_pos (by rw [e1_of_col h₀,e1_of_col hq];decide)]
    have hg : Index.Tag N 0 P.length 0 L ρ [] := by
      refine ⟨hl,hq,hu,g.view,?_,.inl rfl⟩
      exact kids g.ground g.view hq (size P L)
    have hh := subscript d hg hc hv
    have hz : col N P.length ≠ bump N 0 := by rw [hq,bump,e1_of_col h₀];simp
    have hval : cnt N ρ 0 P.length = Om (unit L) := by
      rw [cnt,if_neg hz,if_neg (fun h => hn _ le_rfl hl hu h.1),(hc _ hl).1,oRhs,hh,hg.kids,
        List.map_append,Layers.zero_prefix hg.zeros]
      exact sf_ot (isOT_om.mpr (Layers.single d).1)
    have hh' : list N 0 P.length N.length = P.length :: list N 0 (P++block L []).length N.length := by
      apply eq_of_sorted_mem _ _ (sorted ..)
      · rw [List.pairwise_cons]
        exact ⟨fun i hi => h₁.trans_le (mem.mp hi).2.1,sorted ..⟩
      intro i
      rw [mem,List.mem_cons,mem]
      constructor
      · rintro ⟨⟨hi,ht⟩,hx,_⟩
        rcases hx.eq_or_lt with rfl|hx
        · exact .inl rfl
        refine .inr ⟨⟨hi,ht⟩,?_,hi⟩
        by_contra! hi'
        have hv := g.view.past i hx (by omega)
        have hs := ((par0_spec _).mp ht).2.2 _ hp hx
        rw [e0_of_col hq] at hs;omega
      rintro (rfl|⟨h,hh,hi⟩)
      · exact ⟨⟨hl,hpar⟩,le_rfl,hl⟩
      exact ⟨h,h₁.le.trans hh,hi⟩
    rw [hh',List.map_cons,hval,ih he (hp.trans h₁) (fun i hi => hn i (h₁.le.trans hi)),List.replicate_succ];rfl

include ht
theorem read (he : N = P ++ row L M (n+1)) (hq : quiet P) (ha : Atomic P) (hs : standard N)
    (ho : isOT (psi (unit L) x z) = true)
    (hot : isOT (psi z (app (Snoc.arg P) (mulT (psi (unit L) x z) (n+1))) z) = true) :
    evaluate N = psi z (app (Snoc.arg P) (mulT (psi (unit L) x z) (n+1))) z := by
  have hc := consistent hs.1 hs.2
  obtain ⟨hat,hb⟩ := edge d ht he hq ha hc
  have h₀ := Principal.head (⟨N,hs⟩ : trio.State)
  have hv : (valuation N).v 0 = z := by
    rw [(hc _ (List.length_pos_iff.mpr hat.1)).2,vRhs,e1_of_col h₀,if_pos rfl]
  have hr : (list N 0 P.length N.length).map (cnt N (valuation N) 0) =
      List.replicate (n+1) (psi (unit L) x z) := by
    by_cases hm : M = []
    · subst M;exact blank d he ht hc hat hb.pos h₀ hv (fun _ => no_upgrade d he hq hc hb.pos)
    exact Projection.read d ht hm he hc hat hb.pos h₀ hv ho
  have hp : N.take P.length = P := by rw [he,List.take_left]
  have hp' : standard P := hp ▸ Sibling.take (i:=P.length) hs
  apply evaluate_of hat hs hot
  rw [← summands_mulT_eq (x:=psi (unit L) x z) ⟨_,_,rfl⟩] at hr
  rw [Snoc.arg,children_split hp,List.map_append,hr,Graft.prefix_terms hb hp hs.1 hs.2 hp'.1 hp'.2]
  exact Graft.fold (isOT_arg hot)

#print axioms read
end Free
end Projection
end Ytosk.Inverse.Incline

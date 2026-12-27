import Inverse.VaultJointRow

/-! # In an empty horizontal row only the first upgraded tag disappears -/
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

namespace Joint
variable {σ : Valn}

open Free (strict len)
variable (ht : Tree M x) (ha : Atomic P) (hs : standard N)

include d
theorem no_upgrade (he : N = P ++ row L [] n) (hc : Cons N ρ)
    (hi : P.length < i) (_hl : i < N.length) (ha : par N 1 i = some 0) :
    isUpg N i ≠ true := by
  have hh : row L [] n = tape (List.replicate n L) := by
    clear he
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [row_succ,List.replicate_succ,Vault.Tags.cons,ih,block,Woods.lift_nil,List.append_nil]
  have hd : Horizontal.Valid k (List.replicate n L) := fun _ hm => (List.eq_of_mem_replicate hm).symm ▸ d
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨j,hj,hu⟩
  have hj' := List.mem_range.mp hj
  have hu' : upg N j = some i := by simpa using hu
  obtain ⟨m,hm,hp',_,hs⟩ := upg_spec hu'
  rw [ha] at hp';cases hp'
  rcases lt_or_ge j P.length with hx|hx
  · rcases hs with h|⟨_,h⟩ <;> omega
  rw [hh] at he
  exact (upg_e12 hu').2 ((Horizontal.plain he hd hc hx hj').2 hm)


theorem blank (he : N = P ++ row L [] (n+1)) (hc : Cons N ρ)
    (ha : Atomic N) (hp : 0 < P.length) (h₀ : col N 0 = (0,0,0)) (hv : ρ.v 0 = z)
    (hu' : isUpg N P.length = true) :
    ρ.v P.length = unit L ∧
    (list N 0 P.length N.length).map (cnt N ρ 0) = z :: List.replicate n (Om (unit L)) := by
  have ht : Tree [] z := Tree.two (Interval.high_step 0)
  have hno (i : Nat) := no_upgrade d (i:=i) he hc
  rw [row_succ,← List.append_assoc] at he
  have g := Free.zone he d ht hc
  have hr : (P++block L []).length = P.length+1+(pieces L).length := by rw [len,Free.size];rfl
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
    exact kids g.ground g.view hq (Free.size P L)
  have hh := subscript d hg hc hv
  have hz : col N P.length ≠ bump N 0 := by rw [hq,bump,e1_of_col h₀];simp
  have htop : topped N P.length = true := by
    rw [topped,hg.kids,List.append_nil]
    split
    · rfl
    rename_i hj
    simp [hg.bump (List.mem_of_getLast? hj)]
  have hval : cnt N ρ 0 P.length = z := by
    rw [cnt,if_neg hz,if_pos ⟨hu',htop⟩]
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
  refine ⟨hh,?_⟩
  rw [hh',List.map_cons,hval,Free.blank d he ht hc ha (hp.trans h₁) h₀ hv (fun i hi => hno i (h₁.trans_le hi))]
  rfl

include ha hs
theorem read_blank (he : N = P ++ row L [] (n+1)) (hu : active P = true) (hb : Knows P L b)
    (hot : isOT (psi z (app b (mulT (Om (unit L)) n)) z) = true) :
    evaluate N = psi z (app b (mulT (Om (unit L)) n)) z := by
  have ht : Tree [] z := Tree.two (Interval.high_step 0)
  have h := side d ht ha hs he
  obtain ⟨hv,hr⟩ := blank d he (consistent hs.1 hs.2) h.atom h.pos
    (Principal.head (⟨N,hs⟩ : trio.State)) (first h hs) (h.active_eq.trans hu)
  have hi := hb.eq h hs hv
  have hb' : sumN ((children P 0).map (cnt N (valuation N) 0) ++ [z]) = b := by
    rw [sumN_snoc,show sumN _ = b from hi,add_z_right,sf_ot (isOT_app_left (isOT_arg hot))]
  apply evaluate_of h.atom hs hot
  rw [← summands_mulT_eq (x:=Om (unit L)) ⟨_,_,rfl⟩] at hr
  rw [Snoc.arg,Free.children_split h.take,List.map_append,hr,
    ← List.singleton_append,← List.append_assoc,← hb']
  exact Graft.fold (by rw [hb'];exact isOT_arg hot)

#print axioms read_blank

end Joint
end Projection
end Ytosk.Inverse.Incline

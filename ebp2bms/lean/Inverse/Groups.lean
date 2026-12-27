import Inverse.Fence

/-! # A list of forests under sibling (211) columns -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open Stack (Tree)
variable {M N P : Mat} {i j k : Nat} {ρ : Valn} {x : T} {L : List (Mat × T)}

def piece (M : Mat) := (2,1,1) :: TRIO.shiftr01 3 0 M
def pieces (L : List (Mat × T)) : Mat := L.flatMap fun r => piece r.1
def starts (a : Nat) : List (Mat × T) → List Nat
  | [] => []
  | (M,_)::L => a :: starts (a+1+M.length) L

def rootsValue (N : Mat) (ρ : Valn) (i : Nat) := sumN ((children N i).map ρ.o)
def Sound (L : List (Mat × T)) := ∀ p ∈ L, Tree p.1 p.2

theorem first (h : L ≠ []) (P : Mat) : col (P ++ pieces L) P.length = (2,1,1) := by
  simpa only [Nat.add_zero] using (Blocks.col_right P (pieces L) 0).trans
    (show col (pieces L) 0 = (2,1,1) by cases L with
     | nil => contradiction
     | cons => rfl)

theorem mark (P M : Mat) :
    P ++ piece M = section3 (P ++ [(2,1,1)]) M := by
  simp [piece,section3,shift,Graft.graft,TRIO.shiftr01,Lift.up,Function.comp_def]

theorem step (P M : Mat) (x : T) (L : List (Mat × T)) :
    P ++ pieces ((M,x)::L) = section3 (P ++ [(2,1,1)]) M ++ pieces L := by
  rw [← mark,List.append_assoc]; rfl

theorem lower {a : Nat} (h : j ∈ starts a L) : a ≤ j := by
  induction L generalizing a with
  | nil => simp [starts] at h
  | cons p L ih =>
    rcases p with ⟨M,x⟩
    rw [starts,List.mem_cons] at h
    rcases h with rfl|h
    · exact le_rfl
    have := ih h
    omega

theorem ordered (a : Nat) (L : List (Mat × T)) : (starts a L).Pairwise (· < ·) := by
  induction L generalizing a with
  | nil => simp [starts]
  | cons p L ih =>
    rcases p with ⟨M,x⟩
    rw [starts,List.pairwise_cons]
    exact ⟨fun j hj => by have := lower hj; omega,ih _⟩

structure View (N : Mat) (a : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  safe : Protected N a
  past : ∀ i, a ≤ i → i < N.length → 2 ≤ entry N 0 i
  hits : ∀ i, i ∈ starts a L ↔ a ≤ i ∧ i < N.length ∧ entry N 0 i = 2
  cols : ∀ i ∈ starts a L, col N i = (2,1,1)
  sums : (starts a L).map (rootsValue N ρ) = L.map Prod.snd

theorem view (he : N = P ++ pieces L) (ht : Sound L) (hc : Cons N ρ) :
    View N P.length L ρ := by
  induction L generalizing P with
  | nil =>
    have hh : N = P := by simpa [pieces] using he
    clear he
    subst N
    exact ⟨fun i j hi hj => (hi.not_gt hj).elim,fun i hi hj => (hi.not_gt hj).elim,
      fun i => by simp [starts]; omega,by simp [starts],rfl⟩
  | cons p L ih =>
    rcases p with ⟨M,x⟩
    let Q := P ++ [(2,1,1)]
    have hq : Q.length = P.length+1 := by simp [Q]
    have hq' : Q.length-1 = P.length := by omega
    have hm : Tree M x := ht (M,x) (by simp)
    have he' : N = section3 Q M ++ pieces L := he.trans (step ..)
    have hv := ih he' (fun p hp => ht p (by simp [hp]))
    rw [length] at hv
    have hs : Q.length + M.length ≤ N.length := by simp [he',length]
    have hb : Block N Q M 2 1 := by
      refine ⟨hs,?_,by omega,?_,Tower.inv hm,?_⟩
      · change N.take (Q.length + M.length) = section3 Q M
        rw [← length,he',List.take_left]
      · rw [hq']
        exact (Blocks.col_right P [(2,1,1)] 0)
      intro hl
      have hn : L ≠ [] := by
        rintro rfl
        simp [he',pieces,length] at hl
      rw [he',← length]
      exact e0_of_col (first hn _)
    have hrow : ∀ i, P.length < i → i < Q.length+M.length → 2 < entry N 0 i := by
      intro i hi hi'
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Q.length ≤ i by omega)
      rw [hb.at_row (by omega)]; omega
    have hedge := hb.at_edge
    rw [hq'] at hedge
    have hv' := hv
    rw [hq] at hv'
    refine ⟨hq' ▸ hb.protect hv.safe,?_,?_,?_,?_⟩
    · intro i hi hl
      rcases Nat.lt_or_ge i (Q.length+M.length) with h|h
      · exact hb.after (by omega) h
      exact hv.past i h hl
    · intro i
      rw [starts,List.mem_cons,hv'.hits]
      have hx : entry N 0 P.length = 2 := e0_of_col hedge
      by_cases h : i = P.length
      · subst i; omega
      by_cases ha : P.length < i ∧ i < Q.length+M.length
      · have := hrow _ ha.1 ha.2; omega
      omega
    · intro i hi
      rw [starts,List.mem_cons] at hi
      rcases hi with rfl|h
      · exact hedge
      exact hv'.cols i h
    · have hh := hb.value hm hc
      rw [hq'] at hh
      rw [starts,List.map_cons,hv'.sums,List.map_cons]
      exact congrArg (· :: L.map Prod.snd) hh

def stem (k : Nat) := Mlen (width k-1)
def chain (k : Nat) (L : List (Mat × T)) := stem k ++ pieces L

theorem stem_length (k : Nat) : (stem k).length = width k-1 := Mlen_length

theorem chunk_eq (k : Nat) : chunk k = stem k ++ [(2,1,1)] := by
  have hw : 3 ≤ width k := by unfold width; omega
  have hb : bcol (width k-1) = (2,1,1) := by
    unfold bcol
    split_ifs <;> simp <;> unfold width at * <;> omega
  unfold chunk stem Mlen
  conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ width k by omega),List.range_succ]
  rw [List.map_append,List.map_singleton,hb]

theorem cons_chain (k : Nat) (M : Mat) (x : T) (L : List (Mat × T)) :
    chain k ((M,x)::L) = push k M ++ pieces L := by
  rw [chain,step,← chunk_eq]; rfl

theorem children_eq (h : View N (width k-1) L ρ)
    (hp : N.take (width k) = chunk k) :
    children N (width k-2) = starts (width k-1) L := by
  have hw : 3 ≤ width k := by unfold width; omega
  have he : entry N 0 (width k-2) = 1 := by
    rw [← entry_take _ _ (show width k-2 < width k by omega),hp,chunk,
      Mlen_e0 (by omega),if_neg (by omega)]
    unfold width; omega
  apply children_eq_of (ordered ..)
  intro j
  rw [h.hits,par0_spec]
  constructor
  · rintro ⟨hl,hj,hj',hs⟩
    have ht : entry N 0 j = 2 := by
      by_cases hg : j = width k-1
      · subst j
        rw [← entry_take _ _ (by omega : width k-1 < width k),hp,chunk,
          Mlen_e0 (by omega),if_neg (by omega)]
        unfold width; omega
      have hh := hs (width k-1) (by omega) (by omega)
      rw [← entry_take _ _ (by omega : width k-1 < width k),hp,chunk,
        Mlen_e0 (by omega),if_neg (by omega)] at hh
      unfold width at *; omega
    exact ⟨by omega,hl,ht⟩
  rintro ⟨hj,hl,he'⟩
  refine ⟨hl,by omega,by omega,fun i hi hi' => ?_⟩
  rw [he']; exact h.past i (by omega) (by omega)

theorem facts (he : N = chain k L) (hn : L ≠ []) (ht : Sound L) (hc : Cons N ρ) :
    Continuity.Spine N k ∧
    (children N (width k-2)).map (rootsValue N ρ) = L.map Prod.snd := by
  have hv := view (P := stem k) he ht hc
  rw [stem_length] at hv
  have hw : 3 ≤ width k := by unfold width; omega
  have hs : width k ≤ N.length ∧ N.take (width k) = chunk k := by
    cases L with
    | nil => contradiction
    | cons p L =>
      rcases p with ⟨M,x⟩
      rw [he,cons_chain,List.length_append,Continuity.len]
      exact ⟨by omega,by rw [List.take_append_of_le_length (by rw [Continuity.len]; omega),
        Continuity.pre]⟩
  have hj := children_eq hv hs.2
  refine ⟨⟨hs.1,hs.2,fun i hi => hv.past i (by omega),?_,?_⟩,by rw [hj,hv.sums]⟩
  · intro j hj hl hu
    have := hv.safe j 1 (by omega) hl hu
    omega
  rw [hj]
  intro j h
  rw [hv.cols j h,← bump_take _ (by omega : width k-2 < width k),hs.2,chunk,bump,
    Mlen_e0 (by omega),Mlen_e1 (by omega),if_neg (by omega)]
  simp; unfold width; omega

def argument (xs : List T) := sumN (one :: xs.map omega)
def level (xs : List T) := omega (argument xs)

theorem last_subscript (he : N = chain k L) (hn : L ≠ []) (ht : Sound L) (hc : Cons N ρ)
    (ho : isOT (level (L.map Prod.snd)) = true) :
    ρ.v (width k-2) = level (L.map Prod.snd) := by
  obtain ⟨h,hv⟩ := facts he hn ht hc
  have hw : 3 ≤ width k := by unfold width; omega
  have hl : width k-2 < width k := by omega
  have h2 : entry N 2 (width k-2) = 1 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg (by omega),if_neg (by unfold width; omega)]
  have hh : (children N (width k-2)).map (bumpTerm N ρ (width k-2)) =
      (L.map Prod.snd).map omega := by
    rw [← hv,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (h.bumps i hi)]; rfl
  rw [(hc _ (hl.trans_le h.size)).2,vRhs,h.row1 hl (by omega),h2,if_neg one_ne_zero,
    if_neg one_ne_zero,h.par1 hl (by omega),vOpt,h.zero hc,add_z_left,hh]
  exact sf_ot ho

theorem data (he : N = chain k L) (hn : L ≠ []) (ht : Sound L)
    (hd : Continuity.Seed k (level (L.map Prod.snd))) (hs : Std N) (hs' : N ≠ SRO) :
    (valuation N).o 0 = F k (level (L.map Prod.snd)) ∧
    Snoc.arg N = tw (level (L.map Prod.snd)) (k+1) ∧
    evaluate N = F k (level (L.map Prod.snd)) := by
  have hc := consistent hs hs'
  have h := (facts he hn ht hc).1
  have hv := last_subscript he hn ht hc hd.single.1
  have ho := hd.result h hc hv
  have ha : Atomic N := by
    have hh := h.size
    refine ⟨List.length_pos_iff.mp (by unfold width at hh; omega),?_⟩
    intro i hi hl
    by_cases hi' : i < width k
    · rw [h.ent hi']
      exact (chunk_atom k).2 _ hi (by simpa [chunk])
    exact lt_of_lt_of_le (by decide : 0 < 2) (h.past i (by omega) hl)
  have ha' := atom hc ha hs hs' (by rw [ho]; exact hd.outer)
  exact ⟨ho,hd.argument h hc hv,(ha'.value hs hs').trans ho⟩

#print axioms view
#print axioms data
end Ytosk.Inverse.Groups

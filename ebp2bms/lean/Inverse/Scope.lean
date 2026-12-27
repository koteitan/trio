import Inverse.Repeated

/-! # Recovering standard submatrices from the (211) branches -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
open BMRank (rank)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M Q P : Mat} {k n : Nat} {x y : T} {L R : List (Mat × T)}
variable {N S D E : trio.State}

theorem prefix_state (h : E.1 = P ++ Q) : ∃ A : trio.State, A.1 = P := by
  induction Q using List.reverseRecOn generalizing E with
  | nil => exact ⟨E,by simpa using h⟩
  | append_singleton Q a ih =>
    apply ih (E := trio.step E 1)
    change expand E.1 1 = _
    rw [expand_one,h,← List.append_assoc,List.length_append,List.length_singleton,
      Nat.add_sub_cancel,List.take_left]

theorem piece_lt (h : TRIO.seqlex M Q) (L : List (Mat × T)) :
    TRIO.seqlex (piece M ++ pieces L) (piece Q) := by
  refine .inr ⟨rfl,?_⟩
  change TRIO.seqlex (TRIO.shiftr01 3 0 M ++ pieces L) (TRIO.shiftr01 3 0 Q)
  induction M generalizing Q with
  | nil =>
    cases Q with
    | nil => contradiction
    | cons a Q =>
      cases L with
      | nil => exact TRIO.seqlex_nil_iff.mpr (by simp [TRIO.shiftr01])
      | cons p L => exact .inl (Or.inl (show 2 < a.1 + 3 by omega))
  | cons a M ih =>
    cases Q with
    | nil => contradiction
    | cons b Q =>
      rcases h with h|⟨rfl,h⟩
      · left
        change TRIO.collt (a.1+3,a.2.1+0,a.2.2) (b.1+3,b.2.1+0,b.2.2)
        unfold TRIO.collt at *
        simp only at *; omega
      exact .inr ⟨rfl,ih h⟩

theorem pieces_cons (P M : Mat) (x : T) (L : List (Mat × T)) :
    P ++ pieces ((M,x)::L) = P ++ piece M ++ pieces L := by
  rw [List.append_assoc]; rfl

theorem bound_head (he : E.1 = P ++ piece N.1 ++ pieces R)
    (hd : D.1 = P ++ piece M ++ pieces L) (hr : rank D ≤ rank E) :
    ¬TRIO.seqlex N.1 M := by
  intro h
  apply hr.not_gt
  rw [Peel.lex,hd,he,List.append_assoc,List.append_assoc,TRIO.seqlex_append_cancel]
  exact TRIO.seqlex_append_mono (piece_lt h R) _

theorem more (he : E.1 = P ++ piece N.1)
    (hd : D.1 = P ++ piece M ++ pieces L) (hr : rank E ≤ rank D)
    (hh : ¬TRIO.seqlex N.1 M) : N.1 = M := by
  rcases TRIO.seqlex_total N.1 M with e|h|h
  · exact e
  · contradiction
  apply (hr.not_gt _).elim
  rw [Peel.lex,hd,he,List.append_assoc,TRIO.seqlex_append_cancel]
  exact piece_lt h L

theorem piece_step (P : Mat) (hv : Third.Moves M) (i : Nat) :
    expand (P ++ piece M) i = P ++ piece (expand M i) := by
  obtain ⟨h₁,e₁⟩ := hv.graft_step (P := [])
  obtain ⟨h₂,e₂⟩ := h₁.graft_step (P := [])
  rw [mark,mark,section3,section3,shift,shift,h₂.graft_step.2,e₂,e₁]

theorem piece_zero (P : Mat) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (i : Nat) : expand (P ++ piece M) i =
      P ++ pieces (List.replicate i (expand M 1,z)) := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have he : P ++ piece M = P ++ piece (expand M 1) ++ [(3,0,0)] := by
    conv_lhs => rw [hd]
    simp [piece,TRIO.shiftr01,List.append_assoc]
  rw [he,repeat_step _ _ z]

def Bounded (L : List (Mat × T)) (N : trio.State) : Prop :=
  (∀ p ∈ L, ∃ S : trio.State, S.1 = p.1 ∧ rank S ≤ rank N) ∧
  L.Pairwise (fun p q => ¬TRIO.seqlex p.1 q.1)

theorem Bounded.mono (h : Bounded L S) (h' : rank S ≤ rank N) : Bounded L N :=
  ⟨fun p hp => by obtain ⟨A,hA,hb⟩ := h.1 p hp; exact ⟨A,hA,hb.trans h'⟩,h.2⟩

theorem Bounded.cons (h : Bounded L N) (x : T) : Bounded ((N.1,x)::L) N := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,h.2⟩⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,rfl,le_rfl⟩
    exact h.1 p hp
  intro p hp
  obtain ⟨S,hS,hb⟩ := h.1 p hp
  change ¬TRIO.seqlex N.1 p.1
  rw [← hS,← Peel.lex]; exact hb.not_gt

theorem bounded (he : E.1 = P ++ pieces (List.replicate n (N.1,z)))
    (hd : D.1 = P ++ pieces L) (hr : rank D ≤ rank E) : Bounded L N := by
  induction N using WellFounded.induction bm4_wf generalizing E P n L with
  | h N ih =>
    induction n generalizing P L with
    | zero =>
      cases L with
      | nil => simp [Bounded]
      | cons p L =>
        apply (hr.not_gt _).elim
        rw [Peel.lex,he,hd,show pieces (List.replicate 0 (N.1,z)) = [] from rfl,List.append_nil]
        exact TRIO.seqlex_prefix (by simp [pieces,piece]) _
    | succ n rec =>
      cases L with
      | nil => simp [Bounded]
      | cons p L =>
        rcases p with ⟨M,x⟩
        rw [List.replicate_succ,pieces_cons] at he
        have hd' := hd
        rw [pieces_cons] at hd'
        obtain ⟨A,ha⟩ := prefix_state he
        rcases lt_or_ge (rank D) (rank A) with hl|hl
        · have hne : N.1 ≠ [] := by
            intro hn
            have hh := Peel.lex.mp hl
            rw [hd',ha,hn,List.append_assoc,TRIO.seqlex_append_cancel] at hh
            simp [piece,TRIO.shiftr01,TRIO.collt] at hh
            generalize _ ++ pieces L = Q at hh
            cases Q <;> contradiction
          have ha' : A.1 ≠ [] := by rw [ha]; simp [piece]
          rw [BMRank.eqn A ha',Ordinal.lt_iSup_iff] at hl
          obtain ⟨i,hi⟩ := hl
          have hle := Order.lt_succ_iff.mp hi
          have hi' : (trio.step A i).1 = expand (P ++ piece N.1) i := by
            change expand A.1 i = _; rw [ha]
          have go (j l : Nat)
              (hh : (trio.step A i).1 = P ++ pieces (List.replicate l ((trio.step N j).1,z))) :
              Bounded ((M,x)::L) N := by
            have hr' : trio.Rel (trio.step N j) N := ⟨hne,j,rfl⟩
            exact (ih _ hr' hh hd hle).mono (BMRank.decrease hr').le
          by_cases hz : col N.1 (N.1.length-1) = (0,0,0)
          · exact go 1 i (hi'.trans (piece_zero _ hne hz i))
          apply go i 1
          rw [hi',piece_step _ (Peel.move N hne hz)]
          simp [pieces]; rfl
        have hm := more ha hd' hl (bound_head he hd' hr)
        subst M
        exact (rec he hd').cons x

theorem below (he : E.1 = push k N.1) (hd : D.1 = chain k L) (hr : rank D ≤ rank E) :
    Bounded L N := by
  apply bounded (n := 1) _ hd hr
  change E.1 = chain k [(N.1,z)]
  rw [cons_chain,he]; simp [pieces]

theorem window (hd : D.1 = chain k L) (hl : rank D < rank (A k)) :
    ∃ n, rank (B k n) < rank D ∧ Bounded L (B k n) := by
  have hne : D.1 ≠ [] := by
    rw [hd,chain]
    exact List.length_pos_iff.mp (by rw [List.length_append,stem_length]; unfold width; omega)
  rw [BMRank.eqn (A k) (Forest.base (k+1)).1,Ordinal.lt_iSup_iff] at hl
  have hx : ∃ n, rank D ≤ rank (B k (n+1)) := by
    obtain ⟨n,hh⟩ := hl
    exact ⟨n,(Order.lt_succ_iff.mp hh).trans (BMRank.le (expansion_reach (A k) (Nat.le_succ n)))⟩
  classical
  refine ⟨Nat.find hx,?_,below (B_succ _ _) hd (Nat.find_spec hx)⟩
  generalize he : Nat.find hx = i
  cases i with
  | zero => rw [BMRank.empty (B_zero k)]; exact BMRank.pos hne
  | succ i => exact lt_of_not_ge (Nat.find_min hx (by omega : i < Nat.find hx))

theorem certificate (hd : D.1 = chain k L) (hl : rank D < rank (A k))
    (ih : Earlier D) :
    ∀ p ∈ L, Certified p.1 ∧ evaluate p.1 < top k := by
  obtain ⟨n,hb,h⟩ := window hd hl
  have ht := ih _ (BMRank.rank_lt_iff.mp hb)
  intro p hp
  obtain ⟨S,he,hr⟩ := h.1 p hp
  have hu : evaluate S.1 ≤ evaluate (B k n).1 := by
    rcases hr.eq_or_lt with hh|hh
    · rw [Common.injective hh]
    exact ht.cut.upper (BMRank.rank_lt_iff.mp hh).to_reflTransGen
  rw [← he]
  refine ⟨ih _ (BMRank.rank_lt_iff.mp (hr.trans_lt hb)),hu.trans_lt ?_⟩
  cases n with
  | zero => rw [empty]; exact z_lt_psi _ _ _
  | succ n => rw [value]; exact seq_lt_top _ _

def label (M : Mat) := (M,evaluate M)
def Placed (k : Nat) (L : List (Mat × T)) :=
  Sound L ∧ ∀ p ∈ L, p.2 < top k

theorem placed {W : List Mat} (hd : D.1 = chain k (W.map label))
    (hl : rank D < rank (A k)) (ih : Earlier D) :
    Placed k (W.map label) := by
  have he := certificate hd hl ih
  constructor <;> intro p hp <;> obtain ⟨M,hm,rfl⟩ := List.mem_map.mp hp
  · exact (he _ hp).1
  · exact (he _ hp).2

#print axioms bounded
#print axioms window
#print axioms placed
end Ytosk.Inverse.Groups

import Inverse.Series

/-! # Removing the last (110) case in the induction above Series.summit -/
namespace Ytosk.Inverse.Limit
open T Relation Forest Graft Snoc
open Stack (Tree Roots)
open Googology Googology.Notation.ExBuchholz

variable {P M : Mat} {i j : Nat} {s t : T}

/-- All summands are uncountable. No standardness is needed in this definition. -/
def High (t : T) : Prop := ∀ q ∈ summands t, Om one ≤ q

theorem high_psi {a b c : T} : High (psi a b c) ↔ a ≠ z ∧ High c := by
  have he : Om one ≤ psi a b z ↔ a ≠ z := by
    rw [← not_lt,lt_om_iff,lt_one_iff]
    simp [lev]
  simp [High,summands,he]

theorem high_add : ∀ {s t : T}, High s → High t → High (add s t)
  | z,_,_,h => by rwa [add]
  | psi a b c,z,h,_ => by rwa [add_z_right]
  | psi a b c,psi d e f,h,g => by
    rw [add]
    split
    · exact g
    · exact high_psi.mpr ⟨(high_psi.mp h).1,high_add (high_psi.mp h).2 g⟩

theorem high_sf : ∀ {s : T}, High s → High (sf s)
  | z,h => h
  | psi a b c,h => by
    rw [sf,sp_eq_spArg]
    apply high_add _ (high_sf (high_psi.mp h).2)
    exact high_psi.mpr ⟨sf_ne_z (high_psi.mp h).1,by simp [High,summands]⟩

theorem high_sum (l : List T) (h : ∀ t ∈ l, High t) : High (sumN l) := by
  suffices ∀ a : T, High a → High (l.foldl (fun x y => sf (add x y)) a) from
    this z (by simp [High,summands])
  induction l with
  | nil => exact fun _ h => h
  | cons t l ih =>
    intro a ha
    exact ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')) _
      (high_sf (high_add ha (h _ List.mem_cons_self)))


theorem high_arg (ha : Atomic P) (hp : Std P) (hn : P ≠ SRO) (hi : SInvX (diag P)) :
    High (arg P) := by
  have hl : P.length < (diag P).length := by rw [diag_len]; omega
  have hk : children (diag P) 0 = children P 0 ++ [P.length] := by
    have hh := children_split_x (diag_len P).symm
      (mem_children_iff.mpr ⟨hl,(diag_par ha hi).1⟩)
    rw [← children_take] at hh
    rwa [show (diag P).take P.length = P from List.take_left] at hh
  have h0 := (sInvX_std' hp).resolve_left hn
  have hc := consistent hp hn
  unfold arg
  apply high_sum
  intro t ht
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp ht
  have h1 : entry P 1 i ≠ 0 := by
    obtain ⟨l,r,he⟩ := List.append_of_mem hi'
    rw [he,List.append_assoc,List.cons_append] at hk
    have hj := sib_le hi.loc.1 _ _ _ hk P.length (by simp)
    have hev : col (diag P) i = col P i := by
      rw [← col_take _ (mem_children hi').2,diag,List.take_left]
    have h2 := h0.r0p _ _ (mem_children_iff.mp hi').2
    rw [lastcol,hev,col_eq_entries] at hj
    rw [h0.e00] at h2
    simp only [colLe] at hj
    omega
  have ho : High ((valuation P).o i) := by
    rw [(hc i (mem_children hi').2).1,oRhs]
    exact high_sf (high_psi.mpr ⟨v_ne_z_of_e1 hc (mem_children hi').2 h1,
      by simp [High,summands]⟩)
  unfold cnt
  split_ifs <;> first | exact ho | simp [High,summands]

theorem seed (ha : Atomic P) (hr : Ready P) (hi : SInvX (diag P)) :
    ∃ b, Graft.Seed P b := by
  have hp := hr.1.data.1
  have hn := hr.1.data.2.1
  obtain ⟨b,hb⟩ := shape (consistent hp hn) ha hp
  rw [raw_root ha hr.1] at hb
  exact ⟨b,ha,hb ▸ hr.1,hr.2,high_arg ha hp hn hi⟩

theorem diag_ready (ha : Atomic P) (hr : Ready P)
    (hs : Std (diag P)) (hn : diag P ≠ SRO) : Ready (diag P) := by
  obtain ⟨_,h⟩ := seed ha hr ((sInvX_std' hs).resolve_left hn)
  have g := advance h hs hn
  exact ⟨by unfold Certified; rw [g.tree.eval]; exact g.tree,g.argOT⟩

theorem between (ha : Atomic P) (hr : Ready P)
    (hs : Std (diag P)) (hn : diag P ≠ SRO) (A : trio.State)
    (hl : TRIO.seqlex A.1 (diag P)) : Certified A.1 := by
  have h := (diag_ready ha hr hs hn).1
  by_cases he : A.1 = []
  · rw [he]; exact Tree.two (Interval.high_step 0)
  exact h.path ⟨_,hs,hn⟩ rfl (Interval.reach_lex _ _ he hl).to_reflTransGen

theorem before_diag (P Q : Mat) : TRIO.seqlex (P ++ (1,0,0) :: Q) (diag P) := by
  apply BMRank.lex_append
  exact .inl (by simp [TRIO.collt])

theorem with_low (ha : Atomic P) (hr : Ready P)
    (hs : Std (diag P)) (hn : diag P ≠ SRO) (A : trio.State)
    (hl : ∃ Q, A.1 = P ++ (1,0,0) :: Q) : Certified A.1 := by
  obtain ⟨Q,hq⟩ := hl
  exact between ha hr hs hn A (by rw [hq]; exact before_diag _ _)



/-! ## The first low column is created at a diagonal expansion. -/

structure First (N : Mat) (i : Nat) : Prop where
  pos : 0 < i
  bound : i < N.length
  low : col N i = (1,0,0)
  prior : ∀ j, 0 < j → j < i → 0 < entry N 0 j ∧ col N j ≠ (1,0,0)

theorem First.transport {N : Mat} {k : Nat} (h : First N i)
    (hk : i < k) (he : N.take k = M.take k) :
    First M i ∧ M.take i = N.take i := by
  have hl := congrArg List.length he
  rw [List.length_take,List.length_take] at hl
  have hi := h.bound
  refine ⟨⟨h.pos,by omega,?_,?_⟩,?_⟩
  · rw [← col_take _ hk,← he,col_take _ hk,h.low]
  · intro j hj hh
    rw [← entry_take _ _ (lt_trans hh hk),← col_take M (lt_trans hh hk),← he,
      entry_take _ _ (lt_trans hh hk),col_take _ (lt_trans hh hk)]
    exact h.prior j hj hh
  · have he' := congrArg (List.take i) he
    simpa [List.take_take,min_eq_left hk.le] using he'.symm

theorem origin {r L d e n : Nat} (hlen : r+L+1 = M.length)
    (h : First (TRIO.gexp M r L d e n) i) (hx : r+L ≤ i)
    (h0 : entry M 0 0 = 0) : i = r+L ∧ r = 0 ∧ d = 1 ∧ e = 0 := by
  have hi := h.bound
  rw [TRIO.gexp_length hlen] at hi
  have hi0 := h.pos
  have hn : 1 ≤ n := by
    by_contra he
    rw [show n = 0 by omega,zero_mul] at hi
    omega
  have hL : 0 < L := by
    by_contra he
    rw [show L = 0 by omega,mul_zero] at hi
    omega
  let u := i-r
  let k := u/L
  let q := u%L
  have he : i = r+(k*L+q) := by
    unfold k q
    rw [Nat.mul_comm,Nat.div_add_mod]; unfold u; omega
  have hk : k < n := (Nat.div_lt_iff_lt_mul hL).mpr (by unfold u; omega)
  have hk1 : 0 < k := (Nat.div_pos (by unfold u; omega) hL)
  have hq : q < L := Nat.mod_lt _ hL
  have hc := h.low
  rw [he,col,TRIO.gexp_getD_mir hlen hk hq] at hc
  simp only [Prod.mk.injEq,← entry_eq] at hc
  have hp : r+q < r+L := by omega
  have hs : r+q = 0 := by
    by_contra hs
    obtain ⟨hpos,hne⟩ := h.prior (r+q) (by omega) (by omega)
    rw [← col_take _ hp,gexp_take_x hlen hn,col_take _ hp,col_eq_entries] at hne
    rw [← entry_take _ _ hp,gexp_take_x hlen hn,entry_take _ _ hp] at hpos
    apply hne
    simp only [Prod.mk.injEq]; omega
  have hr : r = 0 := by omega
  have hq0 : q = 0 := by omega
  rw [hs,hr,h0,if_pos (TRIO.le1_refl (by omega : 0 < M.length))] at hc
  have hkd : k*d = 1 := by omega
  have he1 : k = 1 ∧ d = 1 := by simpa using hkd
  rw [he1.1,one_mul] at he
  rw [he1.1,one_mul,one_mul] at hc
  exact ⟨by omega,hr,he1.2,by omega⟩


theorem First.parent {n : Nat} (h : First (expand M n) i) (hi : SInvX M) :
    (First M i ∧ M.take i = (expand M n).take i) ∨ M = diag ((expand M n).take i) := by
  have hp := h.pos
  have hb := h.bound
  have hne : M ≠ [] := by intro e; subst M; exact (Nat.not_lt_zero _ hb)
  have hpos := List.length_pos_iff.mpr hne
  by_cases hz : col M (M.length-1) = (0,0,0)
  · left
    rw [expand_zero_last hne hz] at h hb ⊢
    rw [List.length_take] at hb
    exact h.transport (by omega : i < M.length-1) (by simp)
  have hlen : 2 ≤ M.length := by
    by_contra he
    apply hz
    rw [show M.length-1 = 0 by omega,col_eq_entries,hi.e00,hi.r01 _ hi.e00,
      hi.r12 _ (hi.r01 _ hi.e00)]
  have hz' : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
      TRIO.entry M 2 (M.length-1) = 0) :=
    fun hh => hz (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
  obtain ⟨r,hr⟩ := parLast_of hi.e00 hi.r01 hi.r12 hz
  have hrl := par_lt _ _ _ _ hr
  have hl : r+(M.length-1-r)+1 = M.length := by omega
  rw [expand_eq_gexp _ n hlen hz' hr] at h hb ⊢
  rw [TRIO.gexp_length hl] at hb
  by_cases he : i < r+(M.length-1-r)
  · left
    by_cases hn : n = 0
    · subst n
      simp at hb
      exact h.transport hb (by simp [TRIO.gexp,TRIO.gcopies])
    exact h.transport he (gexp_take_x hl (by omega))
  obtain ⟨hx,hr0,hd0,hd1⟩ := origin hl h (by omega) hi.e00
  have hn : 1 ≤ n := by
    by_contra hh
    rw [show n = 0 by omega,zero_mul] at hb
    omega
  right
  rw [hx,gexp_take_x hl hn,show r+(M.length-1-r) = M.length-1 by omega]
  subst r
  have hat : Atomic (M.take (M.length-1)) := by
    refine ⟨List.length_pos_iff.mp (by simp; omega),?_⟩
    intro j hj hj'
    rw [List.length_take] at hj'
    have hp := (h.prior j hj (by omega)).1
    rw [← entry_take _ _ (by omega : j < 0+(M.length-1-0)),gexp_take_x hl hn,
      show 0+(M.length-1-0) = M.length-1 by omega] at hp
    exact hp
  rw [← entry_eq,← entry_eq,hi.e00,Nat.sub_zero] at hd0
  rw [← entry_eq,← entry_eq,hi.r01 _ hi.e00,Nat.sub_zero] at hd1
  have h0 : entry M 0 (M.length-1) = 1 := by split at hd0 <;> omega
  have hp0 : par M 0 (M.length-1) = some 0 := by
    rw [par0_spec,h0,hi.e00]
    refine ⟨by omega,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ hj']
    exact hat.2 j hj (by rw [List.length_take]; omega)
  have h1 := hi.r1s _ _ hp0
  rw [hi.r01 _ hi.e00] at h1
  have h12 := hi.r12 (M.length-1)
  have hc : col M (M.length-1) = (1,1,0) := by
    unfold TRIO.srow at hd0 hd1
    simp only [← entry_eq] at hd0 hd1
    rw [col_eq_entries]
    simp only [Prod.mk.injEq]
    split_ifs at hd0 hd1 <;> omega
  have hlast : M[M.length-1] = (1,1,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hc
  rw [diag,← hlast,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]

theorem First.standard (h : First M i) (hs : Std M) :
    Std (diag (M.take i)) ∧ diag (M.take i) ≠ SRO := by
  induction hs with
  | sro =>
    have h1 := h.low
    have h2 := h.bound
    change i < 5 at h2
    exfalso; interval_cases i <;> revert h1 <;> decide
  | @exp M n hs ih =>
    rcases sInvX_std' hs with he|hi
    · subst M
      rw [expand_SRO_eq] at h
      have hl := h.bound
      rw [Mlen_length] at hl
      have he := e1_of_col h.low
      rw [Mlen_e1 hl,if_neg h.pos.ne'] at he; contradiction
    rcases h.parent hi with ⟨h',he⟩|he
    · rw [← he]; exact ih h'
    · rw [← he]
      refine ⟨hs,?_⟩
      intro e
      have hc := lastcol ((expand M n).take i)
      have hl := diag_len ((expand M n).take i)
      rw [← he,e] at hc hl
      change 5 = _ at hl
      rw [show ((expand SRO n).take i).length = 4 by omega] at hc
      revert hc; decide


def Free (M : Mat) := ∀ i, i < M.length → col M i ≠ (1,0,0)

theorem prev (P Q : Mat) (hp : P ≠ []) {a : Nat × Nat × Nat}
    (hh : a = (1,0,0) ∨ a = (1,1,0) ∧ Q = [])
    (hl : TRIO.seqlex Series.summit (P ++ a :: Q)) :
    Series.summit = P ∨ TRIO.seqlex Series.summit P := by
  cases P with
  | nil => contradiction
  | cons b P =>
    rcases hl with h|⟨h,hl⟩
    · exact .inr (.inl h)
    subst b
    cases P with
    | nil => rcases hh with rfl|⟨rfl,rfl⟩ <;> simp [TRIO.seqlex,TRIO.collt] at hl
    | cons b P =>
      rcases hl with h|⟨h,hl⟩
      · exact .inr (.inr ⟨rfl,.inl h⟩)
      subst b
      cases P with
      | nil => rcases hh with rfl|⟨rfl,rfl⟩ <;> simp [TRIO.seqlex,TRIO.collt] at hl
      | cons b P =>
        rcases hl with h|⟨h,hl⟩
        · exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩)
        subst b
        cases P with
        | nil => rcases hh with rfl|⟨rfl,rfl⟩ <;> simp [TRIO.seqlex,TRIO.collt] at hl
        | cons b P =>
          rcases hl with h|⟨h,_⟩
          · exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩⟩)
          subst b
          cases P with
          | nil => exact .inl rfl
          | cons => exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩⟩⟩)

def Core (A : trio.State) := Atomic A.1 ∧ TRIO.seqlex Series.summit A.1 ∧
    Free A.1 ∧ col A.1 (A.1.length-1) ≠ (1,1,0)

def Good (A : trio.State) := Certified A.1 ∧
    (Atomic A.1 → TRIO.seqlex Series.summit A.1 → Free A.1 → Ready A.1)

theorem prefix_ready {A : trio.State} (ha : Atomic A.1) (hl : TRIO.seqlex Series.summit A.1)
    (ih : ∀ B, TransGen trio.Rel B A → Good B)
    (hi : 0 < i) (hb : i < A.1.length) (hf : ∀ j, j < i → col A.1 j ≠ (1,0,0))
    (hh : col A.1 i = (1,0,0) ∨ col A.1 i = (1,1,0) ∧ i+1 = A.1.length)
    (hs : Std (diag (A.1.take i))) :
    Atomic (A.1.take i) ∧ Ready (A.1.take i) := by
  have ht : Atomic (A.1.take i) := by
    refine ⟨List.length_pos_iff.mp (by simp; omega),?_⟩
    intro j hj hj'
    rw [List.length_take] at hj'
    rw [entry_take _ _ (by omega : j < i)]
    exact ha.2 j hj (by omega)
  have he : A.1 = A.1.take i ++ col A.1 i :: A.1.drop (i+1) := by
    have hc : col A.1 i = A.1[i] := by simp [col,List.getD_eq_getElem?_getD,hb]
    rw [hc,← List.singleton_append,← List.append_assoc,List.take_append_getElem,
      List.take_append_drop]
  have hq := prev _ (A.1.drop (i+1)) ht.1 (a := col A.1 i)
    (hh.imp_right (fun h => ⟨h.1,by rw [h.2,List.drop_length]⟩)) (he ▸ hl)
  refine ⟨ht,?_⟩
  rcases hq with heq | hq
  · rw [← heq]
    exact ⟨by unfold Certified; rw [Series.summit_tree.eval]; exact Series.summit_tree,
      Series.summit_seed.argOT⟩
  have hn := expand_ne_SRO hs 1
  rw [expand_one,diag_len,Nat.add_sub_cancel,diag,List.take_left] at hn
  let B : trio.State := ⟨_,std_take A.2.1 i hb.le,hn⟩
  have hx : TRIO.seqlex B.1 A.1 := by
    exact he.symm ▸ (show TRIO.seqlex B.1 (A.1.take i ++ col A.1 i :: A.1.drop (i+1))
      from TRIO.seqlex_prefix (by simp) _)
  apply (ih B (Interval.reach_lex _ _ ht.1 hx)).2 ht hq
  change Free (A.1.take i)
  intro j hj
  rw [List.length_take] at hj
  rw [col_take _ (by omega : j < i)]
  exact hf j (by omega)


theorem all_of_core (H : ∀ A, Earlier A → Core A → Ready A.1) :
    ∀ A : trio.State, Good A := by
  classical
  intro A
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    have prevs : Earlier A := fun B hB => (ih B hB).1
    by_cases hl : TRIO.seqlex Series.summit A.1
    · suffices main : Atomic A.1 → Certified A.1 ∧ (Free A.1 → Ready A.1) from
        ⟨induction_step prevs (fun ha _ => (main ha).1),fun ha _ => (main ha).2⟩
      intro ha
      have hz := ((sInvX_std' A.2.1).resolve_left A.2.2).e00
      by_cases hf : Free A.1
      · suffices hr : Ready A.1 from ⟨hr.1,fun _ => hr⟩
        by_cases hc : col A.1 (A.1.length-1) = (1,1,0)
        · let x := A.1.length-1
          have hx : x+1 = A.1.length := by
            have := List.length_pos_iff.mpr ha.1; unfold x; omega
          have hp : 0 < x := by
            have he : entry A.1 0 x = 1 := e0_of_col hc
            by_contra hh
            rw [show x = 0 by omega,hz] at he; contradiction
          have he : diag (A.1.take x) = A.1 := by
            have he : A.1[x] = (1,1,0) := by
              simpa [col,← show x = A.1.length-1 from rfl,List.getD_eq_getElem?_getD,
                show x < A.1.length by omega] using hc
            rw [diag,← he,List.take_append_getElem,hx,List.take_length]
          have hs : Std (diag (A.1.take x)) := he.symm ▸ A.2.1
          obtain ⟨ht,hr⟩ := prefix_ready ha hl ih hp (by omega)
            (fun j hj => hf j (by omega)) (.inr ⟨hc,hx⟩) hs
          exact he ▸ diag_ready ht hr hs (by rw [he]; exact A.2.2)
        exact H A prevs ⟨ha,hl,hf,hc⟩
      refine ⟨?_,fun h => (hf h).elim⟩
      simp only [Free,not_forall,not_not] at hf
      let i := Nat.find hf
      obtain ⟨hb,hc⟩ := Nat.find_spec hf
      have hp : 0 < i := by
        have he : entry A.1 0 i = 1 := e0_of_col hc
        by_contra hh
        rw [show i = 0 by omega,hz] at he; contradiction
      have hi : i < A.1.length := hb
      have hmin : ∀ j, j < i → col A.1 j ≠ (1,0,0) :=
        fun j hj hj' => Nat.find_min hf hj ⟨by omega,hj'⟩
      have hfirst : First A.1 i := ⟨hp,hi,hc,fun j hj hj' =>
        ⟨ha.2 j hj (by omega),hmin j hj'⟩⟩
      obtain ⟨hs,hn⟩ := hfirst.standard A.2.1
      obtain ⟨ht,hr⟩ := prefix_ready ha hl ih hp hi hmin (.inl hc) hs
      apply with_low ht hr hs hn
      refine ⟨A.1.drop (i+1),?_⟩
      have hci : A.1[i] = (1,0,0) := by
        simpa [col,List.getD_eq_getElem?_getD,hi] using hfirst.low
      rw [← hci,← List.singleton_append,← List.append_assoc,List.take_append_getElem,
        List.take_append_drop]
    exact ⟨Series.summit_tree.path Series.segment.last rfl
      ((Series.segment.inside_iff Series.contains_high A).mpr hl),fun _ h => (hl h).elim⟩

theorem complete_of_core (H : ∀ A, Earlier A → Core A → Ready A.1) :
    Complete := complete (fun A => (all_of_core H A).1)

theorem obstruction (h : ¬ Complete) :
    ∃ A, Earlier A ∧ Core A ∧ ¬ Ready A.1 := by
  by_contra! hh
  exact h (complete_of_core hh)


open scoped Ordinal

theorem complete_of_indices
    (h : ∀ A : trio.State, Earlier A → ∀ hc : Core A,
      isOT (Snoc.arg A.1) = true ∧ isOT ((valuation A.1).o 0) = true ∧
      ω ^ BMRank.idx ⟨A,hc.1⟩ = BMRank.value ((valuation A.1).o 0)) : Complete := by
  apply complete_of_core
  intro A ih hc
  obtain ⟨ho,hr,he⟩ := h A ih hc
  exact ⟨BMRank.certified_of_rank ih hc.1 hr he,ho⟩

theorem complete_of_bounds
    (h : ∀ A : trio.State, Earlier A → Core A →
      isOT (Snoc.arg A.1) = true ∧ isOT ((valuation A.1).o 0) = true ∧ Remaining.At A.1) :
    Complete := by
  apply complete_of_core
  intro A ih hc
  obtain ⟨ho,hr,he⟩ := h A ih hc
  exact ⟨certify ih hc.1 hr he,ho⟩

end Ytosk.Inverse.Limit

#print axioms Ytosk.Inverse.Limit.First.standard
#print axioms Ytosk.Inverse.Limit.diag_ready
#print axioms Ytosk.Inverse.Limit.all_of_core
#print axioms Ytosk.Inverse.Limit.obstruction
#print axioms Ytosk.Inverse.Limit.complete_of_indices
#print axioms Ytosk.Inverse.Limit.complete_of_bounds


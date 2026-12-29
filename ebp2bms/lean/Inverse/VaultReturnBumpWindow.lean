import Inverse.VaultReturnGrandLeaf

/-! # Compare all previously visible bump rows at a nested index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Cut.BumpAt
namespace Broad

structure BumpWindow (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  pos : 0 < m
  top : entry M 2 (x+m) = 1
  empty : CL (M.take (x+u)) (x+m) = []
  rank : BumpAt M p n rk (a+m)
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  bound : ∀ c ∈ children (M.take (x+u)) (x+m), x+u ∈ children M c →
    ∀ k ∈ children M (c+(a-x)), a+u ≤ k →
      (valuation M).o k < (valuation (M.take b)).o (x+u)

namespace BumpWindow
variable (f : BumpWindow M p n rk x b a r u m)
include f

theorem common (hs : standard M) :
    bumps (M.take (x+u)) (x+m) = children (M.take (x+u)) (x+m) ∧
    bumps (M.take (a+u)) (a+m) = (children (M.take (x+u)) (x+m)).map (· + (a-x)) := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have := f.pos
  have al := f.gap.size
  have hl : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have e := f.link.cl _ (by omega) hl
  have k := f.link.kids _ (by omega) hl
  rw [show x+m+(a-x) = a+m by omega] at e k
  have left := f.empty
  have right : CL (M.take (a+u)) (a+m) = [] := by rw [e,left,List.map_nil]
  have lz := f.top
  have rz := f.rank.bottom
  have lt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),lz]) left
  have rt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),rz]) right
  constructor
  · exact List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h lt))
  exact (List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h rt))).trans k

theorem under (hs : standard M) (hc : c ∈ children (M.take (x+u)) (x+m)) :
    Under M (x+m) c ∧ Under M (a+m) (c+(a-x)) := by
  have := f.inside
  have := f.before
  obtain ⟨l,r⟩ := f.common hs
  have left := mem_bumps.mp (show c ∈ bumps (M.take (x+u)) (x+m) by rwa [l])
  have right := mem_bumps.mp (show c+(a-x) ∈ bumps (M.take (a+u)) (a+m) by rw [r];exact List.mem_map_of_mem hc)
  obtain ⟨_,hl⟩ := left
  obtain ⟨hm,hr⟩ := right
  rw [children_take,List.mem_filter] at hc hm
  have := of_decide_eq_true hc.2
  rw [col_take _ (by omega),bump_take _ (by omega)] at hl hr
  exact ⟨⟨hc.1,hl⟩,⟨hm.1,hr⟩⟩

theorem row (hc : c ∈ children (M.take (x+u)) (x+m)) :
    children (M.take (a+u)) (c+(a-x)) = (children (M.take (x+u)) c).map (· + (a-x)) :=
  f.link.kids _ (by have := (mem_children hc).1;omega) (mem_children hc).2


theorem pull (hl : x ≤ c) (hc : c < x+u) (path : Anc0 M (c+(a-x)) (a+u)) :
    Anc0 M c (x+u) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show x+l+(a-x) = a+l by have := f.before;omega] at path
  exact high_ancestor f.gap (by omega) path


theorem row_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (cmp' : ∀ k ∈ children (M.take (x+u)) c,
      (valuation M).o (k+(a-x)) ≤ (valuation (M.take b)).o k ∧
      ((valuation (M.take b)).o k ≤ (valuation M).o (k+(a-x)) → ¬ Anc0 M k (x+u))) :
    let F := term (M.take b) c
    let G := term M (c+(a-x))
    G ≤ F ∧ (F ≤ G → ¬ Anc0 M c (x+u) ∧
      ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k) := by
  have := f.len
  have := f.size
  have cl := (mem_children hc).2
  have cm := (mem_children hc).1
  rw [List.length_take] at cl
  let A := children (M.take (x+u)) c
  let F := (valuation (M.take b)).o
  let G := (valuation M).o ∘ (· + (a-x))
  obtain ⟨L,left,lateL⟩ := RowCut.kids (M.take b) c (x+u)
  rw [List.take_take,min_eq_left f.len.le] at left
  obtain ⟨R,right,late⟩ := RowCut.kids M (c+(a-x)) (a+u)
  rw [f.row hc] at right
  have l : rowAt (M.take b) c = A.map F ++ L.map F := by rw [rowAt,left,List.map_append]
  have r : rowAt M (c+(a-x)) = A.map G ++ R.map (valuation M).o := by
    rw [rowAt,right,List.map_append,List.map_map]
  have st := Sibling.take (i:=b) H.std
  have leftRow : ∀ e ∈ rowAt (M.take b) c, Single e := List.forall_mem_map.mpr
    (fun _ he => single_o (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children he).2)
  have rightRow := f.rank.row H hv h hh (f.under H.std hc).2
  have lo := isOT_sumN _ (fun _ he => (leftRow _ he).1)
  have ro := isOT_sumN _ (fun _ he => (rightRow.1 _ he).1)
  rw [l] at leftRow
  rw [r] at rightRow
  have old (k) (hk : k ∈ A) : k < x+u := by
    have := (mem_children hk).2
    rw [List.length_take] at this
    omega
  have cmp (k) (hk : k ∈ A) : G k ≤ F k :=
    (cmp' _ hk).1
  have rev (le : term (M.take b) c ≤ term M (c+(a-x))) :
      sumN (A.map F ++ L.map F) ≤ sumN (A.map G ++ R.map (valuation M).o) := by
    rw [← l,← r]
    exact le_of_not_gt fun lt => le.not_gt (omega_lt_omega ro lo lt)
  have still (le : term (M.take b) c ≤ term M (c+(a-x))) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ A,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k := by
    have agree := RowCut.agree leftRow rightRow cmp (rev le)
    refine ⟨?_,fun k hk => agree _ hk⟩
    intro path
    obtain ⟨k,hk,ha⟩ := child_toward path (by omega) (by omega)
    rcases ha.le.lt_or_eq with lt|e
    · have mem : k ∈ A := by
        unfold A;rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true lt⟩
      exact (cmp' _ mem).2 (agree k mem).ge ha
    subst k
    have mem : x+u ∈ children (M.take b) c := by
      rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true f.len⟩
    have last : ∃ S, L = (x+u)::S := by
      rw [left] at mem
      have hx := (List.mem_append.mp mem).resolve_left (fun he => (lt_irrefl _ (old _ he)))
      obtain ⟨D,S,e⟩ := List.append_of_mem hx
      have ord := children_sorted (M.take b) c
      rw [left,e] at ord
      have nil : D = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro z hz
        have lt := (List.pairwise_append.mp (List.pairwise_append.mp ord).2.1).2.2
          z hz _ List.mem_cons_self
        exact lt.not_ge (lateL _ (by rw [e];exact List.mem_append_left _ hz)))
      exact ⟨_,by rw [e,nil,List.nil_append]⟩
    obtain ⟨S,rfl⟩ := last
    rw [List.map_cons] at leftRow
    apply (rev le).not_gt
    apply RowCut.extra leftRow rightRow cmp
    intro e he
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp he
    exact f.bound _ hc hk _ (by rw [right];exact List.mem_append_right _ hk') (late _ hk')
  refine ⟨le_of_not_gt (fun gt => ?_),still⟩
  have nil : R = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro k hk
    have mem : k ∈ children M (c+(a-x)) := by rw [right];exact List.mem_append_right _ hk
    exact (still gt.le).1 (f.pull (by omega) (by omega)
      (anc_between (anc0_of_child mem) _ (by have := f.before;omega) (late k hk))))
  apply gt.not_ge
  apply omega_le_omegaO ro lo
  rw [nil,List.map_nil,List.append_nil] at rightRow r
  rw [r,l]
  exact RowCut.extend leftRow rightRow cmp

theorem closed (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (pl : Pieces (RowsAt (M.take b) (x+m)))
    (le : weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (a+m)))
    (sharp : Sharp M rk (rk false (a+m)))
    (cmp : Controls M x b a u m) :
    ∀ c ∈ children (M.take (x+u)) (x+m), ¬ Anc0 M c (x+u) := by
  have := f.inside
  have := f.len
  have al := f.gap.size
  obtain ⟨left,right⟩ := f.common H.std
  obtain ⟨L,el⟩ := bumps_extend (by omega : x+m < x+u) (M.take b)
  rw [List.take_take,min_eq_left f.len.le,left] at el
  obtain ⟨R,er⟩ := bumps_extend (by omega : a+m < a+u) M
  rw [right] at er
  have sl : ∀ t ∈ one :: (bumps (M.take b) (x+m)).map (term (M.take b)), Single t := by
    have ht := pl.terms
    rw [RowsAt,blocks,List.map_map] at ht
    exact ht
  have sr := f.rank.terms H hv h hh sharp
  have ot := isOT_sumN _ (fun _ he => (sl _ he).1)
  have ot' : ∀ t ∈ one :: (bumps M (a+m)).map (term M), Single t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rfl,z,z,rfl⟩
    exact sr.1 _ ht
  have bound := isOT_sumN _ (fun _ ht => (ot' _ ht).1)
  have same (c) (hc : c ∈ children (M.take (x+u)) (x+m)) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k := by
    apply (f.row_bound H hv h hh hc (cmp _ hc)).2
    by_contra! lt
    apply le.not_gt
    rw [weight_formula,weight_formula]
    apply omega_lt_omega bound ot
    rw [el,List.map_append] at sl ⊢
    rw [er,List.map_append,List.map_map] at sr ⊢
    exact leading_one sl sr (fun _ he => (f.row_bound H hv h hh he (cmp _ he)).1) ⟨_,hc,lt⟩
  exact fun _ he => (same _ he).1

end BumpWindow
end Broad


#print axioms Broad.BumpWindow.closed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

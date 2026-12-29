import Inverse.VaultReturnDirectLoss

/-! # Equality in a bump row can occur only after leaving every old grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}




open Cut.BumpAt

def Controls (M : Mat) (x b a u m : Nat) :=
  ∀ c ∈ children (M.take (x+u)) (x+m), ∀ k ∈ children (M.take (x+u)) c,
    (valuation M).o (k+(a-x)) ≤ (valuation (M.take b)).o k ∧
    ((valuation (M.take b)).o k ≤ (valuation M).o (k+(a-x)) → ¬ Anc0 M k (x+u))

structure BumpBalance (M : Mat) (x b a u m : Nat) : Prop where
  stopped : ¬ New M (a+m) (a+u)
  closed : ∀ c ∈ children (M.take (x+u)) (x+m), ¬ Anc0 M c (x+u) ∧
    ∀ k ∈ children (M.take (x+u)) c,
      (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k
  all : bumps (M.take b) (x+m) = children (M.take (x+u)) (x+m)
  rows : RowsAt (M.take b) (x+m) = RowsAt M (a+m)

namespace Broad
open Cut.BumpAt
namespace LowFrame
variable (f : LowFrame M p n rk x b a r u m)
include f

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
  have rightRow := f.rank.row H hv h hh (f.under H.std hv hc).2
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
    exact f.tail H hv h hh hc hk (by rw [right];exact List.mem_append_right _ hk') (late _ hk')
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

theorem balance (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (sharp : Sharp M rk (rk false (a+m)))
    (cmp : Controls M x b a u m) :
    BumpBalance M x b a u m := by
  have := f.inside
  have := f.len
  have al := f.gap.size
  obtain ⟨pl,pr,le,inc⟩ := f.weights H.std hv h hr f.source f.target f.len f.size al f.base
  obtain ⟨left,right⟩ := f.common H.std hv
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
  have no : ¬ New M (a+m) (a+u) := by
    intro new
    obtain ⟨c,hc,path⟩ := f.active H.std new
    exact (same _ hc).1 path

  have full : RowsAt (M.take b) (x+m) = RowsAt M (a+m) ++ L.map
      (fun c => (children (M.take b) c).map (valuation (M.take b)).o) := by
    unfold RowsAt
    rw [unchanged no (by omega)]
    change (bumps (M.take b) (x+m)).map _ = (bumps (M.take (a+u)) (a+m)).map _ ++ _
    rw [el,right,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    have cl := (mem_children hc).2
    rw [List.length_take] at cl
    have eq : children (M.take b) c = children (M.take (x+u)) c := by
      rw [children_take,children_take]
      apply List.filter_congr
      intro k hk
      have : k < x+u := lt_of_not_ge fun ge => (same _ hc).1
        (anc_between (anc0_of_child hk) _ (by omega) ge)
      simp [this,this.trans f.len]
    simp only [Function.comp_apply,eq,f.row hc,List.map_map]
    exact List.map_congr_left (fun k hk => ((same _ hc).2 _ hk).symm)
  cases L with
  | nil => exact ⟨no,same,by simpa using el,by simpa using full⟩
  | cons c L =>
    apply (le.not_gt _).elim
    apply weight_strict pl pr
    exact ⟨_,_,_,[],full,(List.append_nil _).symm,by simp⟩
end LowFrame
end Broad


#print axioms Broad.LowFrame.row_bound
#print axioms Broad.LowFrame.balance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

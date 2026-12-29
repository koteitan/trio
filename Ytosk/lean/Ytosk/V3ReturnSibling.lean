import Ytosk.V3ReturnShift
import Ytosk.V3T0S

/-! Inserting columns just before a final block. We allow nonzero middle
entries and keep track of exactly which earlier values the block reads. -/
namespace Ytosk.ReturnTree
open T

structure Insert (M N : Mat) (d g : Nat) : Prop where
  len : M.length + g = N.length
  cols : ∀ a, a < M.length → col N (shk d g a) = col M a
  parents : ∀ a, a < M.length → par N 0 (shk d g a) = (par M 0 a).map (shk d g)

namespace Insert
variable {M N : Mat} {d g a b : Nat} (H : Insert M N d g)
include H

theorem rows (ha : a < M.length) :
    entry N 0 (shk d g a) = entry M 0 a ∧ entry N 1 (shk d g a) = entry M 1 a ∧
    entry N 2 (shk d g a) = entry M 2 a := by
  simpa only [col_eq_entries,Prod.mk.injEq] using H.cols a ha

theorem chain (ha : a < M.length) :
    ancL N (shk d g a) = (ancL M a).map (shk d g) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    have he := H.parents a ha
    cases h : par M 0 a with
    | none => rw [h] at he; rw [ancL_none he,ancL_none h]; rfl
    | some b =>
      have hb := par_lt _ _ _ _ h
      rw [h,Option.map_some] at he
      rw [ancL_eq he,ancL_eq h,List.map_cons,ih b hb (by omega)]

theorem weak (ha : a < M.length) :
    par N 1 (shk d g a) = (par M 1 a).map (shk d g) := by
  rw [par1_find,par1_find,H.chain ha,(H.rows ha).2.1,List.find?_map]
  congr 1
  apply find?_congr'
  intro b hb
  have := mem_ancL_lt hb
  simp only [Function.comp_apply,(H.rows (a:=b) (by omega)).2.1]

theorem upgrade (hd : d ≤ a) (ha : a < M.length) :
    upg N (shk d g a) = (upg M a).map (shk d g) := by
  have := H.len
  have hs : shk d g a = a+g := if_pos hd
  by_cases hh : a+1 < M.length
  · have he : shk d g (a+1) = shk d g a + 1 := by
      rw [hs,shk,if_pos (by omega)]; omega
    apply upg_transfer _ (shk_inj d g) (H.rows ha).2.1 (H.rows ha).2.2
      (by omega) (H.weak ha) _ _ _ he (H.chain ha)
    · intro b hb
      have := mem_ancL_lt hb
      have h : b < M.length := by omega
      rw [← he,(H.rows h).1,(H.rows hh).1]
      exact ⟨H.weak h,H.cols _ h,Iff.rfl⟩
    · intro b hb
      have := par_lt _ _ _ _ hb
      have h : b < M.length := by omega
      exact ⟨(H.rows h).1,(H.rows h).2.2⟩
    · rw [← he,H.weak hh]
    · rw [← he,H.cols _ hh]
  · cases h : upg M a with
    | some b => have := upg_succ_lt h; omega
    | none =>
      cases he : upg N (shk d g a) with
      | none => rfl
      | some b => have := upg_succ_lt he; omega

theorem used (hd : d < a) : isUpg N (shk d g a) = isUpg M a := by
  have := H.len
  have hs : shk d g a = a+g := if_pos hd.le
  apply Bool.eq_iff_iff.mpr
  simp only [isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,hu⟩
    have := upg_le hu
    have he : b = shk d g (b-g) := by rw [shk,if_pos (by omega)]; omega
    refine ⟨b-g,by omega,?_⟩
    have h := H.upgrade (a:=b-g) (by omega) (by omega)
    rw [← he,hu] at h
    exact (option_map_inj (shk_inj d g)).mp h.symm
  · rintro ⟨b,hb,hu⟩
    have := upg_le hu
    refine ⟨shk d g b,by rw [shk,if_pos (by omega)]; omega,?_⟩
    rw [H.upgrade (by omega) hb,hu]; rfl

theorem kids (hd : d ≤ a) :
    children N (shk d g a) = (children M a).map (shk d g) := by
  have := H.len
  have hs : shk d g a = a+g := if_pos hd
  have each {P : Mat} {u : Nat} (hu : u < P.length) :
      children P u = ((List.range (P.length-u)).filter
        (fun w => decide (par P 0 (u+w) = some u))).map (u + ·) := by
    apply filter_range_window (by omega)
    intro x hx
    have hp : par P 0 x = some u := of_decide_eq_true hx
    have hl := par_lt _ _ _ _ hp
    have := anc0_lt_len (anc0_of_par P 0 _ _ hp) hl.ne
    omega
  by_cases ha : a < M.length
  · rw [each (show shk d g a < N.length by omega),each ha,List.map_map,
        show N.length - shk d g a = M.length - a by omega]
    have he : (shk d g a + ·) = shk d g ∘ (a + ·) := by
      funext w; simp only [Function.comp_apply,shk,if_pos hd,if_pos (show d ≤ a+w by omega)]; omega
    rw [he]
    congr 1
    apply List.filter_congr
    intro w hw
    have := List.mem_range.mp hw
    have hw' : shk d g a + w = shk d g (a+w) := congrFun he w
    rw [hw',H.parents (a+w) (by omega)]
    exact decide_eq_decide.mpr (option_map_inj (shk_inj d g))
  · have emp {P : Mat} {u : Nat} (h : P.length ≤ u) : children P u = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨_,_⟩ := mem_children hx
      omega
    rw [emp (show N.length ≤ shk d g a by omega),emp (by omega)]; rfl

theorem raised (ha : a < M.length) : bump N (shk d g a) = bump M a := by
  rw [bump,bump,(H.rows ha).1,(H.rows ha).2.1]

theorem top (hd : d ≤ a) (ha : a < M.length) :
    topped N (shk d g a) = topped M a := by
  rw [topped,topped,H.kids hd,List.getLast?_map,H.raised ha]
  cases hu : (children M a).getLast? with
  | none => rfl
  | some b =>
    have hb := (mem_children (List.mem_of_getLast? hu)).2
    simp only [Option.map_some,H.cols _ hb]

theorem counted (hd : d ≤ a) (ha : a < M.length) (hb : b ∈ children M a) :
    Counted N (shk d g a) (shk d g b) ↔ Counted M a b := by
  obtain ⟨hab,hb⟩ := mem_children hb
  rw [Counted,Counted,H.top (by omega) hb,H.used (by omega),H.cols _ hb,H.raised ha]

/-- Each external reference can be checked independently. -/
theorem values {ρ σ : Valn} {rk : Bool → Nat → Nat}
    (hm : Cons M ρ) (hn : Cons N σ) (hr : Rk M rk)
    (ext : ∀ x, d ≤ x → x < M.length → ∀ y, y < d →
      (par M 1 x = some y ∨ upg M x = some y) → ρ.v y = σ.v y)
    (hd : d ≤ a) (ha : a < M.length) :
    ρ.o a = σ.o (shk d g a) ∧ ρ.v a = σ.v (shk d g a) := by
  classical
  have := H.len
  have aux (n : Nat) (u : Nat) (du : d ≤ u) (hu : u < M.length) :
      (rk true u < n → ρ.o u = σ.o (shk d g u)) ∧
      (rk false u < n → ρ.v u = σ.v (shk d g u)) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      have hN : shk d g u < N.length := by rw [shk,if_pos du]; omega
      obtain ⟨ho,hc,hv⟩ := hr _ hu
      constructor
      · intro hlt
        rw [(hm _ hu).1,(hn _ hN).1,oRhs,oRhs,(ih u du hu).2 (by omega),
          H.kids du,List.map_map]
        congr 3
        apply List.map_congr_left
        intro j hj
        obtain ⟨huj,hj'⟩ := mem_children hj
        simp only [Function.comp_apply,cnt_eq_ite,H.counted du hu hj]
        split
        · rename_i h
          have := hc _ hj h.1 h.2
          exact (ih j (by omega) hj').1 (by omega)
        · rfl
      · intro hlt
        rw [(hm _ hu).2,(hn _ hN).2,vRhs,vRhs,(H.rows hu).2.1,(H.rows hu).2.2,H.weak hu]
        by_cases h1 : entry M 1 u = 0
        · simp only [h1,if_true]
        obtain ⟨hp,hup,hb⟩ := hv h1
        have read (y) (hy : y < M.length) (he : par M 1 u = some y ∨ upg M u = some y)
            (lt : rk false y < rk false u) : ρ.v y = σ.v (shk d g y) := by
          by_cases h : d ≤ y
          · exact (ih y h hy).2 (by omega)
          rw [shk,if_neg h]
          exact ext u du hu y (by omega) he
        have hpar : vOpt ρ (par M 1 u) = vOpt σ ((par M 1 u).map (shk d g)) := by
          cases he : par M 1 u with
          | none => rfl
          | some p => exact read p ((par_lt _ _ _ _ he).trans hu) (.inl he) (hp _ he)
        rw [if_neg h1,if_neg h1,hpar]
        by_cases h2 : entry M 2 u = 0
        · rw [if_pos h2,if_pos h2,H.upgrade du hu]
          cases he : upg M u with
          | none => rfl
          | some p =>
            have hv' := read p (upg_lt hu he) (.inr he) (hup h2 _ he)
            simp only [Option.map_some,hv']
        rw [if_neg h2,if_neg h2,H.kids du,List.map_map]
        congr 5
        apply List.map_congr_left
        intro j hj
        obtain ⟨huj,hj'⟩ := mem_children hj
        simp only [Function.comp_apply,bumpTerm,H.cols _ hj',H.raised hu]
        split
        · rename_i he
          rw [H.kids (a:=j) (by omega),List.map_map]
          congr 2
          apply List.map_congr_left
          intro v hv'
          obtain ⟨hjv,hv''⟩ := mem_children hv'
          have := hb h2 _ hj he _ hv'
          exact (ih v (by omega) hv'').1 (by omega)
        · rfl
  have := (hr a ha).1
  have he := aux (rk true a+1) a hd ha
  exact ⟨he.1 (by omega),he.2 (by omega)⟩
end Insert


/-- Equal suffixes may overlap and may contain several sibling trees.
The gap is above the common parent, so it cannot supply a nearer parent. -/
theorem overlap_insert {M : Mat} {d i j : Nat} (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hlt : d < j) (he : EqBlock M d j (M.length-j)) :
    Insert (M.take (d+(M.length-j))) M d (j-d) := by
  have hid := (mem_children hd).1
  have hjl := (mem_children hj).2
  have hl : (M.take (d+(M.length-j))).length = d+(M.length-j) := by
    rw [List.length_take]; omega
  have gap (c) (hc : d ≤ c) (hc' : c < j) : entry M 0 d ≤ entry M 0 c := by
    have h0 := he.e0 (t:=0) (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    exact ((par0_spec M).mp (mem_children_iff.mp hj).2).2.2 _ (by omega) hc'
  let f := shk d (j-d)
  have pre (c) (hc : c < d) : f c = c := if_neg (by omega)
  have post (c) (hc : d ≤ c) : f c = c+(j-d) := if_pos hc
  have mono (c b) (h : c < b) : f c < f b := by
    unfold f shk;split <;> split <;> omega
  have colf (a) (ha : a < d+(M.length-j)) : col M (f a) = col M a := by
    by_cases h : a < d
    · rw [pre _ h]
    rw [post _ (by omega)]
    have hh := he (a-d) (by omega)
    rw [show d+(a-d)=a by omega,show j+(a-d)=a+(j-d) by omega] at hh
    exact hh.symm
  have row (a) (ha : a < d+(M.length-j)) : entry M 0 (f a) = entry M 0 a :=
    congrArg Prod.fst (colf _ ha)
  refine ⟨by omega,?_,?_⟩
  · intro a ha
    rw [col_take _ (by omega)]
    exact colf _ (by omega)
  intro a ha
  rw [par_take M 0 _ (by omega)]
  change par M 0 (f a) = (par M 0 a).map f
  by_cases hda : d ≤ a
  · have fa := post a hda
    rcases hda.eq_or_lt with rfl|hda'
    · have hpd := (mem_children_iff.mp hd).2
      rw [fa,show d+(j-d)=j by omega,(mem_children_iff.mp hj).2,hpd,Option.map_some,pre _ hid]
    have lift (c) (hc : c < f a) :
        ∃ b, b < a ∧ (∀ y, f y < c → y < b) ∧ entry M 0 b ≤ entry M 0 c := by
      by_cases h1 : c < d
      · refine ⟨c,by omega,fun y hy => ?_,le_rfl⟩
        rw [← pre c h1] at hy
        exact lt_of_not_ge (fun h => by
          rcases h.eq_or_lt with rfl|h
          · exact (lt_irrefl _ hy)
          · exact (mono _ _ h).not_ge hy.le)
      by_cases h2 : c < j
      · refine ⟨d,hda',fun y hy => ?_,gap _ (by omega) h2⟩
        by_contra! hdy
        rw [post _ hdy] at hy
        omega
      have h3 : d ≤ c-(j-d) := by omega
      refine ⟨c-(j-d),by omega,fun y hy => ?_,?_⟩
      · by_cases h : d ≤ y
        · rw [post _ h] at hy;omega
        omega
      · have hh := row (c-(j-d)) (by omega)
        rw [post _ h3,show c-(j-d)+(j-d)=c by omega] at hh
        exact hh.ge
    cases h : par M 0 a with
    | none =>
      cases hx : par M 0 (f a) with
      | none => rfl
      | some c =>
        obtain ⟨hc,hec,_⟩ := (par0_spec M).mp hx
        obtain ⟨b,hb,_,hh⟩ := lift c hc
        rw [row a (by omega)] at hec
        obtain ⟨u,hu⟩ := par0_some_of hb (hh.trans_lt hec)
        rw [h] at hu;contradiction
    | some b =>
      obtain ⟨hb,heb,near⟩ := (par0_spec M).mp h
      rw [Option.map_some,par0_spec,row a (by omega),row b (by omega)]
      refine ⟨mono _ _ hb,heb,?_⟩
      intro c hbc hc
      obtain ⟨y,hy,hy',hh⟩ := lift c hc
      exact (near y (hy' b hbc) hy).trans hh
  · rw [pre _ (by omega)]
    cases h : par M 0 a with
    | none => rfl
    | some b =>
      have := par_lt _ _ _ _ h
      rw [Option.map_some,pre _ (by omega)]

#print axioms Insert.values
#print axioms overlap_insert
end Ytosk.ReturnTree

import Inverse.VaultReturnInside

/-! # Transport of the counted part through the first difference

At each cut only the last counted child of the common part can
change its output. It can be compared at smaller rank. A strict
comparison bounds an arbitrary new suffix, subject to the argument
test of Divergence.smaller.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M N : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
    {ρ τ : Valn} {A B : List Nat} {P L R : List T}

theorem insert_cl (ins : Insert M N d q) (hd : d ≤ x) (hl : x < M.length) :
    CL N (shk d q x) = (CL M x).map (shk d q) := by
  unfold CL
  rw [ins.kids hd,List.filter_map]
  congr 1
  apply List.filter_congr
  intro c hm
  simp only [Function.comp_apply,ins.counted hd hl hm]

theorem extend_step (H : Data M p) (h : CL (M.take p) x = A ++ c::B) :
    ∃ R, CL M x = A ++ c::R ∧ A.map (valuation M).o = A.map (valuation (M.take p)).o ∧
      (valuation M).v x = (valuation (M.take p)).v x := by
  have hm : c ∈ CL (M.take p) x := by simp [h]
  have hx := (mem_children (cl_mem_children hm)).1.trans (mem_children (cl_mem_children hm)).2
  rw [lenT H.len] at hx
  have I := H.inv
  obtain ⟨R,hR⟩ := cl_prefix H.len I.r0p I.z2 I.sibDec I.z1c I.uat hx
  rw [h,List.append_assoc,List.cons_append] at hR
  have hh := same H hR hm
  exact ⟨_,hR,hh.2.1.symm,hh.1.symm⟩

theorem extend (hs : standard M) (hv : Prior M) (hu : u ≤ M.length)
    (hc : CL (M.take u) x = A ++ c::B) :
    ∃ R, CL M x = A ++ c::R ∧ A.map (valuation M).o = A.map (valuation (M.take u)).o ∧
      (valuation M).v x = (valuation (M.take u)).v x := by
  suffices ∀ v, u ≤ v → v ≤ M.length → ∃ R, CL (M.take v) x = A ++ c::R ∧
      A.map (valuation (M.take v)).o = A.map (valuation (M.take u)).o ∧
      (valuation (M.take v)).v x = (valuation (M.take u)).v x by
    simpa using this _ hu le_rfl
  intro v hl
  induction v,hl using Nat.le_induction with
  | base => exact fun _ => ⟨_,hc,rfl,rfl⟩
  | succ v _ ih =>
    intro hlen
    have ht : (M.take (v+1)).take v = M.take v := by rw [List.take_take,min_eq_left (by omega)]
    have H : Data (M.take (v+1)) v :=
      ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
    obtain ⟨r,he,ha,hb⟩ := ih (by omega)
    rw [← ht] at he ha hb
    obtain ⟨_,h₁,h₂,h₃⟩ := extend_step H he
    exact ⟨_,h₁,h₂.trans ha,h₃.trans hb⟩

theorem align_kids (hs : standard M) (hv : Prior M) (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hst : s < t) (he : CL (M.take (d+t)) (d+s) = A ++ [c]) :
    ∃ L R : List Nat,
      CL (M.take (d+t+1)) (d+s) = A ++ c::L ∧
      CL M (j+s) = A.map (shk d (j-d)) ++ shk d (j-d) c::R ∧
      A.map (valuation (M.take (d+t+1))).o =
        (A.map (shk d (j-d))).map (valuation M).o ∧
      (valuation (M.take (d+t+1))).v (d+s) = (valuation M).v (j+s) := by
  have hl := g.size
  have hlt := g.before
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) := by
    rw [List.take_take,min_eq_left (by omega)]
  have H : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  have hleft := extend_step H (by rwa [ht] : CL ((M.take (d+t+1)).take (d+t)) (d+s) = A ++ [c])
  rw [ht] at hleft
  obtain ⟨L,hL,eL,vL⟩ := hleft
  have hp := insert_cl (g.insert hd hj (by omega)) (by omega : d ≤ d+s)
    (by rw [List.length_take];omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,
    he,List.map_append,List.map_singleton] at hp
  obtain ⟨R,hR,eR,vR⟩ := extend hs hv hl.le hp
  refine ⟨L,R,hL,hR,?_,vL.trans (((synced hs hv hd hj g t le_rfl s hst).2).trans vR.symm)⟩
  rw [eL,eR,List.map_map]
  apply List.map_congr_left
  intro a ha
  have hm := mem_children (cl_mem_children (show a ∈ CL (M.take (d+t)) (d+s) by simp [he,ha]))
  obtain ⟨hl',ha'⟩ := hm
  rw [List.length_take] at ha'
  have h := (synced hs hv hd hj g t le_rfl (a-d) (by omega)).1
  rw [show d+(a-d) = a by omega, show j+(a-d) = shk d (j-d) a by
    rw [shk,if_pos (by omega)];omega] at h
  exact h

/-- C counts the children already present before the split.
The second case records the particular argument that escaped
the bound for the last common child. -/
inductive Need (v : T) (C : Nat) (L R : List T) : Prop
  | fresh (P l r : List T) (x : T) (size : P.length = C)
      (left : L = P ++ l) (right : R = P ++ x::r)
  | rewrite (P l r : List T) (x w b a y : T) (size : P.length+1 = C)
      (left : L = P ++ psi w b z :: l) (right : R = P ++ x::r)
      (lt : x < psi w b z) (term : psi a y z ∈ x::r)
      (trigger : spArg v z (sumN P) < y) (sub : v ≤ a) (lower : a < w)
      (big : step v (spArg v z (sumN P)) w b z ≤ y)

theorem last_common {v e f : T} {l r : List T}
    (hl : Row L) (hr : Row R) (el : L = P ++ e::l) (er : R = P ++ f::r) (hle : f ≤ e) :
    Divergence.Ordered v L R ∨ Need v (P.length+1) L R := by
  rcases lt_or_eq_of_le hle with h|rfl
  · obtain ⟨_,w,b,he⟩ := hl.1 e (by simp [el])
    subst e
    have hr' := hr
    rw [er] at hr'
    by_cases test : ∀ a y, psi a y z ∈ f::r → spArg v z (sumN P) < y →
        v ≤ a → a < w → y < step v (spArg v z (sumN P)) w b z
    · exact .inl (.inr ⟨P,l,f::r,w,b,el,er,of_first (row_append (a:=v) hr').1 h test⟩)
    push Not at test
    obtain ⟨a,y,hm,hb,hs,hw,hbig⟩ := test
    exact .inr (.rewrite P l r f w b a y rfl el er h hm hb hs hw hbig)
  cases r with
  | nil => exact .inl (.inl ⟨l,by rw [el,er];simp⟩)
  | cons x r =>
    exact .inr (.fresh (P ++ [f]) l r x (by simp) (by simp [el]) (by simp [er]))

theorem from_children (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hst : s < t) (ih : Inside M d j t rk (rk true (j+s)))
    (hl : Row (kids (M.take (d+t+1)) (d+s))) (hr : Row (kids M (j+s))) (v : T) :
    Divergence.Ordered v (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) ∨
      Need v (CL (M.take (j+t)) (j+s)).length (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  have hlen := g.size
  have hdj := g.before
  have hsync := insert_cl (g.insert hd hj (by omega)) (by omega : d ≤ d+s)
    (by rw [List.length_take];omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hsync
  rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with hem|⟨A,c,he⟩
  · rw [hsync,hem,List.map_nil]
    cases hh : kids M (j+s) with
    | nil => exact .inl (.inl ⟨_,rfl⟩)
    | cons a l => exact .inr (.fresh [] _ l a rfl rfl rfl)
  obtain ⟨L,R,hL,hR,eq,_⟩ := align_kids H.std hv g hd hj hst he
  have hm := mem_children (cl_mem_children (show c ∈ CL (M.take (d+t)) (d+s) by simp [he]))
  obtain ⟨hxc,hc⟩ := hm
  rw [List.length_take] at hc
  have hmc : shk d (j-d) c ∈ CL M (j+s) := by simp [hR]
  have hh : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hmc).2
  have hlt := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hmc) hh.1 hh.2
  have hcol : j+(c-d) = shk d (j-d) c := by rw [shk,if_pos (by omega)];omega
  have hle : (valuation M).o (shk d (j-d) c) ≤ (valuation (M.take (d+t+1))).o c := by
    have hh' := ih true (c-d) (by omega) (by rw [hcol];exact hlt)
    simp only [Paid,if_true] at hh'
    rw [hcol,show d+(c-d) = c by omega] at hh'
    exact hh'
  rw [hsync,List.length_map,he,List.length_append,List.length_singleton,
      show A.length = (A.map (valuation (M.take (d+t+1))).o).length by simp]
  refine last_common (l:=L.map (valuation (M.take (d+t+1))).o) (r:=R.map (valuation M).o) hl hr ?_ ?_ hle
  · unfold Divergence.kids
    rw [hL,List.map_append,List.map_cons]
  · unfold Divergence.kids
    rw [hR,List.map_append,List.map_cons,eq]

theorem out (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (g : Gap M d j t) (hd : d ∈ children M i)
    (hj : j ∈ children M i) (hst : s < t) (hr : rk true (j+s) < rk true n)
    (ih : Inside M d j t rk (rk true (j+s)))
    (extra : (valuation (M.take (j+t))).o (j+s) < (valuation M).o (j+s) →
      (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
      Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
        (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) →
      Paid M d j t true s) : Paid M d j t true s := by
  have hl := g.size
  have hdj := g.before
  have hlr : j+s < M.length := by omega
  have hll : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hS := Sibling.take (i:=d+t+1) H.std
  have hc := consistent hS.1 hS.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  rcases lt_or_ge ((valuation (M.take (j+t))).o (j+s)) ((valuation M).o (j+s)) with hu|hu
  case inr => exact hu.trans ((synced H.std hv hd hj g).baseline H.std hv g.before hl hst).1
  have hsub : (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) :=
    ih false s hst (h.rank _ hlr).1
  obtain ⟨he,ho⟩ := output h hh hlr hr
  have hleft : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals hc hg hll
  have hright : Row (kids M (j+s)) := by
    refine ⟨?_,hh _ hlr hr⟩
    intro x hx
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hx
    exact ho _ hm
  change (valuation M).o (j+s) ≤ (valuation (M.take (d+t+1))).o (d+s)
  rcases lt_or_eq_of_le hsub with hlt|heq
  · rw [he,o_cl_eq hc hg hll]
    exact (psi_lt_psi_z_iff.mpr (.inl hlt)).le
  rcases from_children H hv h g hd hj hst ih hleft hright ((valuation M).v (j+s)) with ok|need
  · rw [he,o_cl_eq hc hg hll,← heq]
    exact psi_le_psi_arg (ordered_le hleft hright ok)
  exact extra hu heq need

#print axioms align_kids
#print axioms last_common
#print axioms from_children
#print axioms out
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

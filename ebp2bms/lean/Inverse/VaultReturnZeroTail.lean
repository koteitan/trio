import Inverse.VaultReturnZeroOrder

/-! # Bracket the last bottom-zero child without a restriction on the preceding children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroPair.tail (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : StableFrame M x b a r u m) (path : Anc0 M (x+m) (x+l)) (gd : TRIO.le1 M x (x+l))
    (prior : Before M p rk (rk true (a+l))) (lower : Broad.BelowRank M rk (rk true (a+l)))
    (sharp : Broad.Sharp M rk (rk true (a+l)))
    (low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l))
    (high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l))
    (pair : ZeroPair M x b a r u l q) (common : LeadingEq M x b a l q)
    (par : x+l ∈ CL (M.take b) c)
    (prev : a+l ∈ CL (M.take (a+u)) k)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (a+l)) {A : List Nat}
    (ea : CL (M.take (x+u)) (x+l) = A ++ [x+q]) :
    ∃ D F, LevelTail M x b a u l q D F := by
  have := pair.old
  have := (mem_children f.left).1
  have := path.le
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  have ql : x+q < (M.take (x+u)).length := by rw [List.length_take];omega
  have er := f.link.cl (x+l) (by omega) (by have := (mem_children pair.left.child).1;omega)
  rw [ea,List.map_append,List.map_singleton,show x+l+(a-x) = a+l by omega,
    show x+q+(a-x) = a+q by omega] at er
  obtain ⟨D,F,ed,ef,fix⟩ := common.at_child H.std hv f.len f.size ea
  have li := (mem_children (cl_mem_children par)).2
  have ri := (mem_children (cl_mem_children prev)).2
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have left := cl_vals (consistent sl.1 sl.2) (hv _ f.size).1.1 li
  have right := cl_vals (consistent sr.1 sr.2) (hv _ al).1.1 ri
  obtain ⟨_,_,fr,root⟩ := extend H.std hv al.le er
  have up := pair.rise_iff gd
  have win : ¬ Outrun ((valuation (M.take b)).o (x+q)::D.map (valuation (M.take b)).o)
      ((valuation M).o (a+q)::F.map (valuation M).o) := by
    apply pair.right.order H hv h hh prior lower sharp sm ef _
      (pair.left.level H.std hv safe f.size par (by omega) up same)
    · rw [fix,← same,← List.map_cons,← List.map_append,← ed]
      rw [o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1 li] at high
      exact high
    rw [fix,← List.map_cons,← List.map_append,← ed]
    exact left
  refine ⟨D,F,⟨A,ea,er,ed,ef⟩,?_,head_le win,?_,?_⟩
  · apply head_le
    apply pair.left.order_prior H.std hv safe f.size par (by omega) ed _
      (pair.right.level H.std hv safe al prev (by omega) up.symm (root.symm.trans same.symm))
    · rw [← fix,fr,← List.map_cons,← List.map_append,← er,same,root]
      rw [o_cl_eq (consistent sr.1 sr.2) (hv _ al).1.1 ri] at low
      exact low
    rw [← fix,fr,← List.map_cons,← List.map_append,← er]
    exact right
  · intro tie gt;rw [tie] at win;exact win (gt.cons _)
  intro gain tie nil
  obtain ⟨R,e,fr,root⟩ := extend H.std hv al.le er
  have st := Sibling.take (i:=a+u) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];have := pair.inside;omega :
    a+l < (M.take (a+u)).length),(output h hh (by have := pair.inside;omega) sm).1,root,t2B,
    er,ef,nil,List.map_append,List.map_append,List.map_singleton,List.map_singleton,fr,tie] at gain
  exact lt_irrefl _ gain


#print axioms ZeroPair.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

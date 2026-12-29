import Inverse.VaultReturnOpeningTail

/-! # A prefix still tall at the first differing return stops at the revealed term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Opened.cut (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hu : u < b) (hl : b ≤ M.length) :
    ∃ S, CL (M.take b) i = CL (M.take u) i ++ c::S := by
  obtain ⟨S,he⟩ := short_cl hs hv hu.le hl i
  obtain ⟨T',ht⟩ := short_cl hs hv hu hl i
  have mem : c ∈ CL (M.take b) i := by rw [ht];exact List.mem_append_left _ f.counted
  rw [he,List.mem_append] at mem
  have h := mem.resolve_left f.hidden
  cases S with
  | nil => contradiction
  | cons k S =>
    have le := first_new hs hv f.child f.old hu.le hl he
    have ord := cl_sorted (M.take b) i
    rw [he] at ord
    obtain rfl : c = k := (List.mem_cons.mp h).resolve_right
      (fun m => le.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m))
    exact ⟨S,he⟩

variable {U w z' : T} {P R D : List T}

theorem Opened.target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : Opened M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (tall : U < lev w)
    (eq : P ++ [w] = kids (M.take u) i ++ z'::R) :
    P = kids (M.take u) i ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  have small := le.trans_lt lt
  have len : u < b := by omega
  have full := total
  rw [eq,List.append_assoc,List.cons_append] at full
  have slot := f.slot H.std hv len hl full
  rw [f.only H.std hv hz mid branch l hl small] at slot
  obtain ⟨A,ea⟩ := f.cut H.std hv len hl.le
  have tail : (List.map (valuation (M.take b)).o A) = R ++ D := by
    rw [Divergence.kids,ea,List.map_append,List.map_cons,Divergence.kids] at full
    have e := (prefix_slot full (by simp)).1
    rw [e] at full
    exact (List.cons.inj (List.append_cancel_left full)).2
  rcases nil_or_snoc R with rfl|⟨S,v,rfl⟩
  · have last : w = z' := by simpa using congrArg List.getLast? eq
    rw [last] at eq
    exact ⟨List.append_cancel_right eq,last.trans slot⟩
  rw [← List.cons_append,← List.append_assoc] at eq
  have last : w = v := Option.some.inj ((List.getLast?_eq_some_iff.mpr ⟨P,rfl⟩).symm.trans
    (List.getLast?_eq_some_iff.mpr ⟨_,eq⟩))
  subst v
  have mem : w ∈ A.map (valuation (M.take b)).o := by simp [tail]
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have ord := cl_sorted (M.take b) i
  rw [ea] at ord
  have ck := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 k hk
  have col : k ∈ CL (M.take b) i := by simp [ea,hk]
  have st := Sibling.take (i:=b) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
  exact (tall.not_ge ((f.later H hv ht hz mid branch l hl small col ck).trans le)).elim


#print axioms Opened.target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

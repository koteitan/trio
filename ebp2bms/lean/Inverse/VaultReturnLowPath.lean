import Inverse.VaultReturnLowGain

/-! # The changing grandchild lies on the path to the final shared column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem last_path (hs : standard M) (hl : u < M.length)
    (br : HighBranch M a (u-1)) (hc : c ∈ children M a)
    (hk : k < u) (path : Anc0 M c k) (lo : entry M 1 k ≤ entry M 1 a)
    (suffix : ∀ l, k ≤ l → l < u → Anc0 M c l → Anc0 M k l)
    (last : ∀ j ∈ CL (M.take u) a, j ≤ c) :
    Anc0 M c (u-1) := by
  classical
  have := path.le
  have := (mem_children hc).1
  by_contra hn
  have bad : ∃ j, k ≤ j ∧ j < u ∧ ¬ Anc0 M c j := ⟨u-1,by omega,by omega,hn⟩
  let j := Nat.find bad
  obtain ⟨le,lt,out⟩ : k ≤ j ∧ j < u ∧ ¬ Anc0 M c j := Nat.find_spec bad
  have kj := le.lt_of_ne (by intro e;exact out (e ▸ path))
  have before (l) (cl : c ≤ l) (lj : l < j) : Anc0 M c l := by
    rcases le_total l k with h|h
    · exact anc_between path _ cl h
    exact of_not_not fun ne => Nat.find_min bad lj ⟨h,by omega,ne⟩
  have aj := anc_between br.path j (by omega) (by omega)
  obtain ⟨d,hd,sub⟩ := child_toward aj (by omega) (by omega)
  have cd : c < d := by
    by_contra! h
    have ne : d ≠ c := by intro e;subst d;contradiction
    exact not_anc_sib hd hc ne (anc_between sub c h (by omega))
  obtain rfl : d = j := sub.le.eq_or_lt.resolve_right (fun lt => not_anc_sib hc hd cd.ne (before _ cd.le lt))
  have jump := (unseen_child hs hd (br.high _ hd (by omega)).1 lt
    (fun h => cd.not_ge (last _ h))).1
  obtain ⟨q,hp,hq,_⟩ := upg_spec jump
  have high := (br.high _ hd (by omega)).1
  rw [par1_of_child (mem_children_iff.mp hd).2 (by omega)] at hq
  obtain rfl := Option.some.inj hq
  have gd := le1_par1_up (le1_self (by omega)) hp (by omega)
  have edge := before (j-1) (by omega) (by omega)
  have kk := suffix (j-1) (by omega) (by omega) edge
  exact lo.not_gt ((le1_window gd.2.1 (row_one gd)).mp gd k
      ((anc0_of_child hc).trans path) kk (by omega))



theorem grand_path (hs : standard M) (hv : Prior M) (hl : u < M.length)
    (br : HighBranch M a (u-1)) (hc : c ∈ children M a)
    (hb : Under M c j) (hk : k ∈ children M j) (ku : k < u)
    (lo : entry M 1 k ≤ entry M 1 a)
    (inc : (valuation (M.take u)).o k < (valuation M).o k)
    (last : ∀ l ∈ CL (M.take u) a, l ≤ c) :
    Anc0 M k (u-1) := by
  have := (mem_children hb.1).1
  have := (mem_children hk).1
  have top := (br.high _ hc (by omega)).2
  have ch : j ∈ children (M.take u) c := by
    rw [children_take,List.mem_filter];exact ⟨hb.1,decide_eq_true (by omega)⟩
  have child : k ∈ children (M.take u) j := by
    rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true ku⟩
  obtain ⟨A,ea⟩ := grew_last hs hv hl.le (by rw [entry_take M 2 (by omega),top];decide)
    ch (anc0_of_child child) ku inc
  obtain ⟨B,eb⟩ := grew_last hs hv hl.le (by rw [entry_take M 2 (by omega),show entry M 2 j = 1 from e2_of_col hb.2];decide)
    child (.refl k) ku inc
  have suffix (l) (kl : k ≤ l) (lu : l < u) (path : Anc0 M c l) : Anc0 M k l := by
    have size : l < (M.take u).length := by rw [List.length_take];omega
    have h := anc0_last_child (show (children (M.take u) c).getLast? = some j by simp [ea])
      (anc0_to_take path lu) (by omega) size
    exact anc0_of_take (anc0_last_child (by simp [eb]) h kl size)
  exact suffix _ (by omega) (by omega) (last_path hs hl br hc ku
    ((anc0_of_child hb.1).trans (anc0_of_child hk)) lo suffix last)

#print axioms last_path
#print axioms grand_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

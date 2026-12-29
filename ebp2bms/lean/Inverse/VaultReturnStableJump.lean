import Inverse.VaultReturnHiddenIndex

/-! # Forward upgrade targets are fixed by the preceding slots -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem stable_jump (hs : standard M) (hv : Prior M) (hc : c ∈ children M i)
    (hu : upg M (c-1) = some c) (old : c < u) (le : u ≤ b) (hl : b < M.length)
    (same : ∀ e ∈ CL (M.take u) i, e < c →
      (valuation (M.take b)).o e ≤ (valuation (M.take u)).o e) :
    (valuation (M.take u)).v c = (valuation (M.take b)).v c := by
  have := (mem_children hc).1
  suffices ∀ t, u ≤ t → t ≤ b →
      (valuation (M.take u)).v c = (valuation (M.take t)).v c from this _ le le_rfl
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih =>
    intro l
    have eq : (M.take (t+1)).take t = M.take t := by rw [List.take_take,min_eq_left (by omega)]
    have H : Data (M.take (t+1)) t :=
      ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [eq];exact (hv _ (by omega)).1.1⟩
    refine (ih (by omega)).trans ?_
    rw [← eq]
    refine StrictTake.hidden_index H (hv _ (by omega)).1.1 ?_
      (by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩)
      (by rwa [upg_take M (by omega)]) (by omega) le_rfl
    rw [eq]
    intro e he hec
    have prev : c ∈ children (M.take t) i := by
      rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
    have early := cl_earlier prev he hec
    rw [List.take_take,min_eq_left (by omega)] at early
    obtain ⟨R,er⟩ := short_cl hs hv old.le (by omega) i
    have mem : e ∈ CL (M.take u) i := by rw [er];exact List.mem_append_left _ early
    exact (prior_le hs hv (by omega) (by omega) (by omega)).antisymm
      ((prior_le hs hv (by omega) l hl).trans ((same e mem hec).trans
        (prior_le hs hv (by omega) ht (by omega))))

theorem stable_jump_full (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (hc : c ∈ children M i)
    (hu : upg M (c-1) = some c) (old : c < u) (le : u ≤ b) (hl : b < M.length)
    {R : List T} (same : kids M i = kids (M.take u) i ++ R) :
    (valuation (M.take u)).v c = (valuation (M.take b)).v c := by
  have := H.len
  apply stable_jump H.std hv hc hu old le hl
  intro e he ec
  have eq := same_slots H.std hv (by omega : u ≤ M.length) le_rfl
    (by rw [List.take_length];exact same : kids (M.take M.length) i = kids (M.take u) i ++ R) he
  rw [List.take_length] at eq
  obtain ⟨S,hs⟩ := cl_extend H.std hv (by omega : u ≤ M.length) i
  have hm : e ∈ CL M i := by rw [hs];exact List.mem_append_left _ he
  exact ((prior_le H.std hv (by omega) (by omega : b ≤ p) (by omega)).trans
    ((grow H h hh (by omega : e < p)).1 ((rank_at_child h hm).trans hr))).trans_eq eq

theorem Opened.stable (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hu : u < b) (hl : b < M.length) {R : List T}
    (same : kids (M.take b) i = kids (M.take u) i ++ R) :
    (valuation (M.take u)).v c = (valuation (M.take b)).v c :=
  stable_jump hs hv f.child (unseen_child hs f.child f.high f.old f.hidden).1 f.old hu.le hl
    (fun _ he _ => (same_slots hs hv hu.le hl.le same he).le)


#print axioms stable_jump_full
#print axioms Opened.stable
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Inverse.VaultMarker

/-! # Reading the common suffix without assuming correctness of any marker -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

theorem raw (h : Badge.Reading 1 M x) (s : Atomic P) (hP : standard P) (he : Snoc.arg P = b)
    (hm : M ≠ []) (hs : standard (P ++ M)) (ht : isOT (app b x) = true) :
    Snoc.arg (P ++ M) = app b x := by
  have hw := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := Badge.protect s hw hi hm (by simpa [Groups.Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 hP.1 hP.2
  have hx : isOT (app (sumN (Graft.terms P)) x) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [he]; exact ht

  unfold Snoc.arg
  rw [Woods.split_children,List.map_append,hsuf,hh,← he]; exact fold hx

theorem read (h : Badge.Reading 1 M x) (s : Atomic P) (hP : standard P)
    (he : Snoc.arg P = b) (hm : M ≠ []) (hs : standard (P ++ M))
    (ht : isOT (psi z (app b x) z) = true) :
    evaluate (P ++ M) = psi z (app b x) z := by
  rw [Weak.eval_atomic (h.shape.atomic s) hs.1 hs.2,raw h s hP he hm hs (isOT_arg ht),
    ← sp_eq_spArg,sp_fold (app b x) z ht];rfl

theorem larger (k : Nat) : Inlay.arg < tw one (k+2) := by
  have hh : one < tw one (k+1) := by
    rw [← Markers.tw_snoc];exact Markers.tw_ge k (by decide)
  have hx : wT < tw one (k+1) := by
    have h₁ : z < tw one k := z_lt_of_ne_z (tw_ne_z_of (by decide : one ≠ z) k)
    exact psi_lt_psi.mpr (.inl h₁)
  exact psi_lt_psi.mpr (.inl hx)

theorem large (k : Nat) (x : T) : ∀ q ∈ summands (tw one (k+2)), Low.part x ≤ q := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (psi_lt_psi.mpr (.inl (show one < wT by decide)) : Low.part x < Inlay.arg).le.trans (larger k).le

theorem transfer (ho : isOT (Low.val Inlay.arg x) = true) (hb : Inlay.arg ≤ b)
    (ht : isOT (psi z b z) = true) (hg : ∀ q ∈ summands b, Low.part x ≤ q) :
    isOT (Low.val b x) = true := by
  have hm : app Inlay.arg (Low.part x) ≤ app b (Low.part x) := by
    rcases hb.eq_or_lt with e|e
    · rw [e]
    exact (ALbC.app_le_of_lt_ge e hg).trans (le_app_self _ _)
  have hi := isOT_app_of (isOT_arg ht) (isOT_app_right (isOT_arg ho)) hg
  refine isOT_psi_iff.mpr ⟨rfl,hi,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt ht q hq).trans_le (le_app_self _ _)
  exact (comps_lt ho q (by rw [comps_app];exact List.mem_append_right _ hq)).trans_le hm

def endM (k : Nat) : trio.State := ⟨(A k).1 ++ suffix,suffix_standard k⟩
def val (k : Nat) := Inlay.Sub.initial.val (tw one (k+2)) Row.lastT

theorem val_ot (k : Nat) : isOT (val k) = true :=
  transfer Upper.top_tree.data.2.2.ot (larger k).le (Markers.top_ot k) (large _ _)

theorem read_row {S : Nat → Mat} (h : Row S x)
    (hs : standard ((A k).1 ++ panel 1 (S 1)))
    (ho : isOT (Inlay.Sub.initial.val (tw one (k+2)) x) = true) :
    evaluate ((A k).1 ++ panel 1 (S 1)) = Inlay.Sub.initial.val (tw one (k+2)) x := by
  have hr := (Row.panel_pre (h.pre 1)).read (March.empty 1)
    (by rw [app_z_right];exact isOT_app_right (isOT_arg ho))
  rw [List.append_nil,app_z_right] at hr
  exact read hr.simple (Forest.base _) (A k).2 (Gaps.first_arg k)
    (by simp [panel,fixed,shell,Normal.block]) hs ho

theorem eval_end (k : Nat) : evaluate (endM k).1 = val k :=
  read_row Row.last_row (suffix_standard k) (val_ot k)

theorem seq (k n : Nat) :
    cof (val k) = .omega ∧ fs (val k) (natT n) =
      Inlay.Sub.initial.val (tw one (k+2)) (mulT Row.tip n) := by
  have hv := Inlay.Sub.initial.val_lim (tw one (k+2)) (by decide : Row.lastT ≠ z) (Row.last_fs n).1 n
  rw [(Row.last_fs _).2] at hv
  exact hv

theorem step_matrix (k n : Nat) :
    expand (endM k).1 n = (A k).1 ++ panel 1 (Row.runs n 1) := by
  change expand ((A k).1 ++ (fixed 1 ++ Row.lastM 1)) _ = _
  rw [← List.append_assoc,Row.last_expand,List.append_assoc];rfl

theorem step_eval (k n : Nat) :
    evaluate (expand (endM k).1 n) = fs (val k) (natT n) := by
  have hs : standard (expand (endM k).1 n) := (trio.step (endM k) _).2
  have ho := (Normal.omega_ot (val_ot k) (seq k n).1 n).1
  rw [(seq _ _).2] at ho ⊢
  rw [step_matrix] at hs ⊢
  exact read_row (Row.pairs n) hs ho

theorem exact_indices (k i n : Nat) :
    evaluate (expand (endM k).1 i) = fs (val k) (natT n) ↔ i = n := by
  rw [step_eval]
  exact (Nested.increasing (seq k 0).1).injective.eq_iff

#print axioms exact_indices
#print axioms eval_end
#print axioms step_eval
end Ytosk.Inverse.Vault.Replay

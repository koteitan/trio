import Inverse.VaultWalkPrefix

/-! # No additional frame hypothesis is necessary on the whole standard domain -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem recover (H : Data M p) (ho : Sound (M.take p)) (hg : Good3 M (valuation M)) :
    FrameOT M (valuation M) := by
  intro i hi A j C he
  have hc := consistent H.std.1 H.std.2
  obtain ⟨rk,hk⟩ := rk_std H.std.1 H.std.2
  have h : Ready M (valuation M) rk i := ⟨hc,hk,hi,
    fun d hd _ => hg.ot_v d hd,fun d hd _ => hg.ot_o d hd⟩
  have hj : j ∈ CL M i := by simp [he]
  by_cases ht : j ∈ CL (M.take p) i
  · obtain ⟨ha,hmap,R,hr⟩ := same H he ht
    have hi' := mem_children (cl_mem_children ht)
    have hb := ho.2 i (hi'.1.trans hi'.2) A j R hr
    rw [ha,hmap] at hb
    exact hb
  have hnil : C = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e hh
    exact ht (H.old hj (by simp [he,hh]) ((sib_order (cl_sorted _ _) he).2 e hh))
  subst C
  obtain ⟨y,hy⟩ := o_psi_sub hc (mem_children (cl_mem_children hj)).2
  rw [sf_ot (h.child hj).2.1] at hy
  apply frame_before_last h (cl_vals hc hg hi).2 (hg.ot_o i hi) he hy
  by_cases hjp : j = p
  · subst j
    have hh := (h.leaf hj H.len).1
    rw [(psi.inj (hy.symm.trans hh)).2.1,hh]
    exact z_lt_psi _ _ _
  have hh := H.candidate he hjp (fun hn => ht hn.1)
  exact new_small H h hj ht (hh.2.resolve_right (fun hn => ht hn.2.1)).2.1 hy

theorem sound_of_good (hg : ∀ M, standard M → Good3 M (valuation M))
    (hs : standard M) : Sound M := by
  suffices ∀ n N, standard N → N.length = n → Sound N from this _ _ hs rfl
  intro n
  induction n with
  | zero => exact fun N hs hn => ⟨hg _ hs,fun i hi => by omega⟩
  | succ p ih =>
    intro N hs hn
    have ho := ih _ (Sibling.take hs) (lenT hn.symm)
    exact ⟨hg _ hs,recover ⟨hs,hn.symm,ho.1⟩ ho (hg _ hs)⟩

theorem good_iff : (∀ M, standard M → Good3 M (valuation M)) ↔ Review :=
  ⟨fun h => regular.mpr fun _ hs => sound_of_good h hs,fun h _ hs => (regular.mp h _ hs).1⟩

#print axioms recover
#print axioms good_iff
end Walk
end Ytosk.Inverse.Extension

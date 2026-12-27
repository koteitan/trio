import Inverse.VaultWalkMove

/-! # Every completed call grows, including the calls feeding the parent under examination -/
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

open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


theorem grow_out (hh : Earlier M (valuation M) rk i) (hd : d < p) (hl : rk true d < rk true i)
    (hv : (valuation (M.take p)).v d ≤ (valuation M).v d) (ho : ∀ j, j < p → rk true j < rk true d → (valuation (M.take p)).o j ≤ (valuation M).o j) :
    (valuation (M.take p)).o d ≤ (valuation M).o d := by
  have I := H.inv
  have hs := Sibling.take (i:=p) H.std
  have hc := consistent hs.1 hs.2
  have ht : d < (M.take p).length := by rwa [lenT H.len]
  have hm : d < M.length := by have := H.len;omega
  obtain ⟨hm',hsM⟩ := output h hh hm hl
  have hpM := hh d hm hl
  have hpT := (cl_vals hc H.pre ht).2
  have hsT (e) (he : e ∈ CL (M.take p) d) := single_o hc H.pre (mem_children (cl_mem_children he)).2
  rw [hm',o_cl_eq hc H.pre ht]
  change psi _ (t2B _ _ _) z ≤ _
  rcases nil_or_snoc (CL (M.take p) d) with hn|⟨A,j,hj⟩
  · rw [hn];exact (le_psi_sub hv).trans (psi_arg_le (z_le _))
  obtain ⟨R,hR⟩ := cl_prefix H.len I.r0p I.z2 I.sibDec I.z1c I.uat hd
  have hjt : j ∈ CL (M.take p) d := by simp [hj]
  have hjm : j ∈ CL M d := by simp [hR,hj]
  have hjp := (mem_children (cl_mem_children hjt)).2
  rw [lenT H.len] at hjp
  have hjc : Counted M d j := of_decide_eq_true (List.mem_filter.mp hjm).2
  have hle := ho j hjp ((h.rank d hm).2.1 j (cl_mem_children hjm) hjc.1 hjc.2)
  obtain ⟨_,s,y,ht'⟩ := hsT j hjt
  obtain ⟨hjot,t,w,hj'⟩ := hsM j hjm
  rw [hj] at hR
  have he : CL M d = A ++ j::R := by rw [hR];simp
  have hstep := move H he hjt hjot hle ht' hj'
  rw [hj] at hsT hpT ⊢
  rw [hR,List.map_append] at hpM
  rw [hR] at hsM
  have hp := (List.pairwise_append.mp hpM).1
  have hsub := (same H he hjt).1
  rw [(append_step hsT hpT ht').1,hR]
  rw [← hsub]
  apply psi_arg_le
  conv_rhs => rw [hsub]
  refine hstep.trans ?_
  rw [← (append_step (fun e h => hsM e (List.mem_append_left _ h)) hp hj').1]
  have hsi : ∀ t ∈ (A ++ [j]).map (valuation M).o ++ R.map (valuation M).o, Single t := by
    rw [← List.map_append]
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact hsM _ he
  unfold t2B
  conv_rhs => rw [List.map_append,sumN_append_dec hsi hpM,spArg_app]
  exact le_spArg _ _ _ (isOT_sumN _ (fun t ht => (hsi t (List.mem_append_right _ ht)).1))

theorem grow (hh : Earlier M (valuation M) rk i) (hd : d < p) :
    (rk true d < rk true i → (valuation (M.take p)).o d ≤ (valuation M).o d) ∧ (rk false d < rk true i → (valuation (M.take p)).v d ≤ (valuation M).v d) := by
  suffices ∀ n d, d < p → (rk true d < n → rk true d < rk true i → (valuation (M.take p)).o d ≤ (valuation M).o d) ∧
      (rk false d < n → rk false d < rk true i → (valuation (M.take p)).v d ≤ (valuation M).v d) from
    ⟨fun hl => (this _ d hd).1 hl hl,fun hl => (this _ d hd).2 hl hl⟩
  intro n
  induction n with
  | zero => intro d hd;constructor <;> intro <;> omega
  | succ n ih =>
    intro d hd
    have hm := (h.rank d (by have := H.len;omega)).1
    constructor
    · intro hn hl
      exact grow_out H h hh hd hl ((ih _ hd).2 (by omega) (hm.trans hl))
        (fun j hj he => (ih _ hj).1 (by omega) (he.trans hl))
    intro hn hl
    exact grow_sub H h hd hl (fun j hj he => (ih _ hj).1 (by omega) (he.trans hl))
      (fun j hj he => (ih _ hj).2 (by omega) (he.trans hl))

#print axioms grow
end Walk
end Ytosk.Inverse.Extension

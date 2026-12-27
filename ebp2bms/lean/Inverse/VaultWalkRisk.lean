import Inverse.VaultWalkBound

/-! # A first component failure must occur at a strictly increased old output -/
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

structure Frame (M : Mat) (ρ : Valn) (i : Nat) (A : List Nat) (j : Nat) : Prop where
  order : ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a)
  ot : isOT (psi (ρ.v i) (t2B (ρ.v i) ρ A) z) = true
  pos : ∃ C, CL M i = A ++ j::C

theorem before_step (h : Ready M ρ rk i) {A C : List Nat}
    (he : CL M i = A ++ j::C) (hd : ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hy : ρ.o j = psi (ρ.v j) y z) :
    t2B (ρ.v i) ρ (A ++ [j]) = LimitAt ρ i A j y ∧
      ∀ q ∈ summands (t2B (ρ.v i) ρ A), psi (ρ.v j) y z ≤ q := by
  rw [List.append_cons] at he
  rw [he,List.map_append] at hd
  apply append_step _ (List.pairwise_append.mp hd).1 hy
  intro d hd'
  have hm : d ∈ CL M i := by rw [he];exact List.mem_append_left _ hd'
  exact ⟨(h.child hm).2.2,o_psi_form h.cons (mem_children (cl_mem_children hm)).2⟩

theorem fresh_bound (H : Data M p) (h : Ready M ρ rk i) (hh : Earlier M ρ rk i)
    {A : List Nat} (hf : Frame M ρ i A j) (hn : j ∉ CL (M.take p) i)
    (hp : p ∈ children M j) : Bound ρ i A j := by
  obtain ⟨C,he⟩ := hf.pos
  have hj : j ∈ CL M i := by simp [he]
  have hu := (fresh H hj hn hp).1
  have hd := hf.order
  rw [he,List.map_append] at hd
  intro y hy _
  have hot := (h.child hj).2.2
  rw [hy] at hot
  refine ⟨fun x hx => by rw [fresh_arg H h hj hn hp hy hx];exact z_le _,?_⟩
  intro x hx
  have hs := stored h (sInvXJ_std H.std.1 H.std.2).1 hh he hu (List.pairwise_append.mp hd).1 hx
  exact (comps_lt hf.ot x hs).le.trans (lt_step hot z).le

structure Risk (M : Mat) (p i : Nat) (A : List Nat) (j : Nat) (x y : T) : Prop where
  frame : Frame M (valuation M) i A j
  old : j ∈ CL (M.take p) i
  increased : (valuation (M.take p)).o j < (valuation M).o j
  raised : (valuation M).v i < (valuation M).v j
  output : (valuation M).o j = psi ((valuation M).v j) y z
  suffix : ∃ C, CL M i = A ++ j::C ∧ C.length ≤ 1 ∧ ChgX M p true j
  large : LimitAt (valuation M) i A j y < x


open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


theorem risk (hh : Earlier M (valuation M) rk i) (ho : Valid (M.take p))
    {A : List Nat} (hf : Frame M (valuation M) i A j) (hy : (valuation M).o j = psi ((valuation M).v j) y z)
    (hs : (valuation M).v i < (valuation M).v j) (hx : x ∈ comps ((valuation M).v i) y ∨ x ∈ comps ((valuation M).v i) ((valuation M).v j))
    (hl : LimitAt (valuation M) i A j y < x) : Risk M p i A j x y := by
  obtain ⟨C,he⟩ := hf.pos
  have hj : j ∈ CL M i := by simp [he]
  have hn : ¬ Bound (valuation M) i A j := by
    intro hb
    have ht := hb y hy hs
    exact hl.not_ge (hx.elim (ht.1 _) (ht.2 _))
  have hjp : j ≠ p := by intro ht;subst j;exact hn (last_bound h hj H.len A)
  have ht : ¬ (j ∈ CL (M.take p) i ∧ (valuation (M.take p)).o j = (valuation M).o j) := by
    rintro ⟨ht,heq⟩
    obtain ⟨ha,hmap,R,hr⟩ := same H he ht
    have hw := (ho.2 i).2 A j R hr
    have hp := Sibling.take (i:=p) H.std
    have hm := (mem_children (cl_mem_children ht)).2
    obtain ⟨w,hw'⟩ := o_psi_sub (consistent hp.1 hp.2) hm
    rw [sf_ot (H.pre.ot_v _ hm),heq,hy] at hw'
    have hv := (psi.inj hw').1.symm
    unfold Bound LimitAt t2B at hw
    rw [ha,hmap,heq,hv] at hw
    exact hn hw
  obtain ⟨hjp',⟨_,hp,ht⟩|⟨hc,hj',hchg,hne⟩⟩ := H.candidate he hjp ht
  · exact (hn (fresh_bound H h hh hf ht hp)).elim
  have hc' : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hg := (grow H h hh hjp').1 ((h.rank i h.size).2.1 j (cl_mem_children hj) hc'.1 hc'.2)
  exact ⟨hf,hj',lt_of_le_of_ne hg hne,hs,hy,⟨C,he,hc,hchg⟩,hl⟩

#print axioms fresh_bound
#print axioms risk
end Walk
end Ytosk.Inverse.Extension

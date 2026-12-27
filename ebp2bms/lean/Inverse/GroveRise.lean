import Inverse.GroveStandard

/-! # Increasing the index at every copy of an initial segment -/
namespace Ytosk.Inverse.Grove.Rise
open T Forest Levels Graft
open Normal (Frame feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Mountain (Mass reset)
variable {P M N R A L : Mat} {a b x y g : T} {i j n d r s : Nat} {D E : trio.State}
variable {F : Nat → Nat → Mat}

def chain (F : Nat → Nat → Mat) (d r n : Nat) :=
  (List.range n).flatMap fun j => (d+j,r+j+1,0)::F (r+j+1) (d+j+1)

theorem next (F : Nat → Nat → Mat) (d r n : Nat) :
    chain F d r (n+1) = Normal.block r d (F (r+1) (d+1)) ++ chain F (d+1) (r+1) n := by
  simp [chain,List.range_succ_eq_map,List.flatMap_map,Normal.block,Nat.add_left_comm,Nat.add_comm]

structure Family (g b : T) (F : Nat → Nat → Mat) : Prop where
  mass : Mass b
  root : isOT (psi z b z) = true
  read : ∀ r d, Run g (idx r) d (F (r+1) d) b b

namespace Family
variable (h : Family g b F)
include h

theorem order (ho : isOT (node r y) = true) : isOT (app b (node r y)) = true :=
  isOT_app_of h.mass.ot ho (fun q hq => (Normal.small_node _ _).le.trans (h.mass.mem q hq))

theorem ot_end (hy : y = z ∨ y = b) (ha : isOT (psi a b z) = true) (r : Nat) :
    isOT (psi a (app b (node r y)) z) = true := by
  have ho : isOT (node r y) = true := by
    rcases hy with rfl|rfl
    · exact isOT_om.mpr (isOT_natT _)
    exact Fan.to_node h.root _
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order ho,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  refine lt_of_le_of_lt ?_ (lt_app_of (by simp [node]))
  rcases List.mem_append.mp hq with hv|hv
  · exact (comps_lt ha _ hv).le
  rw [node,comps] at hv
  simp only [List.mem_append,comps,List.not_mem_nil,or_false] at hv
  split at hv
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl|hh|hh
  · exact hy.elim (fun he => he ▸ z_le _) (fun he => he.le)
  · rcases hy with rfl|rfl
    · contradiction
    exact (comps_lt ha _ hh).le
  rw [comps_natT _ _ (comps_mono (z_le _) hh)];exact z_le _

theorem ot (ha : isOT (psi a b z) = true) (r : Nat) :
    isOT (psi a (app b (node r b)) z) = true := h.ot_end (.inr rfl) ha r

theorem edge (hy : y = z ∨ y = b) (ha : isOT (psi a b z) = true) (r : Nat) :
    Ramp.Edge a b b r y ∧ feed a b r y = app b (node r y) := by
  have hh : isOT (node r y) = true := by
    rcases hy with rfl|rfl
    · exact isOT_om.mpr (isOT_natT _)
    exact Fan.to_node h.root _
  have hl : y ≤ b := hy.elim (fun he => he ▸ z_le _) (fun he => he.le)
  have ht := h.order hh
  have he : feed a b r y = app b (node r y) :=
    step_append hh ht (fun e => (hl.not_gt e).elim)
  exact ⟨.inl ⟨fun e => (h.mass.ne e).elim,
    .inl ⟨hh,by rw [he];exact h.ot_end hy ha r,ht,ht,fun _ e => (hl.not_gt e).elim,
      fun e => (h.mass.ne e).elim⟩⟩,he⟩

theorem erase (hy : y = z ∨ y = b) (ha : isOT (psi a b z) = true) (hl : a < idx r) (hr : r < s) :
    Ramp.Edge a b b r (app b (node s y)) ∧
      feed a b r (app b (node s y)) = app b (node s y) := by
  have hh := h.ot_end hy (Fan.to_node h.root r) s
  have hi : Ramp.High (idx r) (app b (node s y)) := by
    refine ⟨fun e => h.mass.ne (app_eq_z e).1,?_⟩
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (Ramp.mass_high h.mass _).2 q hq
    rw [List.mem_singleton.mp hq,show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    intro e
    rcases psi_lt_psi_z_iff.mp e with e|e
    · exact (Strip.mono.monotone (show r+2 ≤ s+1 by omega)).not_gt e
    exact not_lt_z _ e.2
  have he := Ramp.high_feed hi hl hh
  have hf : Frame a b z r (app b (node s y)) := ⟨hh,he.symm ▸ h.ot_end hy ha s,h.order hh,hh,
    fun e => (e rfl).elim,fun _ _ _ e => (hl.ne e).elim⟩
  have hv : Mountain.Beyond b (app b (node s y)) :=
    ⟨_,rfl,by simp [node],Normal.small_node _ _⟩
  exact ⟨.inl ⟨fun e => (h.mass.ne e).elim,.inr ⟨h.mass,hl,hv,hf⟩⟩,
    (reset hl (Mountain.above hv)).trans he⟩

theorem climb (hy : y = z ∨ y = b) (ha : isOT (psi a b z) = true) (hl : a < idx r)
    (hp : Run g a d A b b) (n : Nat)
    (ht : Run g (idx (r+n)) (d+n+1) L y y) :
    ∃ x, Run g a d (A ++ (chain F d r n ++ Normal.block (r+n) (d+n) L)) x (app b (node (r+n) y)) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.edge hy ha r
    rw [Nat.add_zero r,← he,show chain _ _ _ 0 = [] from rfl,List.nil_append]
    exact ⟨_,hp.attach ht hf⟩
  | succ n ih =>
    rw [show r+n.succ = r+1+n by omega,show d+n.succ = d+1+n by omega] at ht
    obtain ⟨_,hx⟩ := ih (a:=idx r) (r:=r+1) (d:=d+1) (Fan.to_node h.root r)
      (Strip.mono (by omega)) (h.read _ _) ht
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase hy ha hl (show r < r+(n+1) by omega)
    rw [← he,next,List.append_assoc,Normal.block,List.cons_append,show d+n.succ = d+1+n by omega]
    exact ⟨_,hp.attach hx hf⟩

omit h in
theorem chain_end (F : Nat → Nat → Mat) (d r n : Nat) :
    chain F d r (n+1) = chain F d r n ++ Normal.block (r+n) (d+n) (F (r+n+1) (d+n+1)) := by
  simp [chain,List.range_succ,Normal.block]

theorem rep (P : Mat) (n : Nat) (hg : g = b) :
    Rep P b (P ++ chain F 1 0 (n+1)) (psi z (app b (node n b)) z) := by
  subst g
  obtain ⟨x,hx⟩ := h.climb (r:=0) (d:=1) (.inr rfl) h.root (by decide) (.root h.root) n (h.read _ _)
  rw [List.nil_append,← chain_end,Nat.zero_add] at hx
  exact ⟨_,_,hx.body,rfl,rfl⟩

end Family
def value (b : T) := psi z (app b Lift.W) z

theorem tree (h : Family b b F) (s : After.Base P b) (hs : standard M) (hn : M ≠ [])
    (hr : Roots M (value b))
    (he : ∀ n, expand M (n+1) = P ++ chain F 1 0 n) : Tree M (value b) := by
  have hc : cof (app b Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  let D : trio.State := ⟨M,hs⟩
  refine (Scheme.solved_seq (D:=D) (H:=Rep P b) (P:=P) hn hr (omega_psi z hc 0).1 ?_ ?_).1
  · intro n
    change ∃ t, Rep P b (expand M (n+2)) t ∧ _
    rw [he]
    refine ⟨_,h.rep P n rfl,h.ot h.root n,?_,?_⟩
    · rw [value,(omega_psi _ hc _).2,fs_app _ (by decide),Mountain.fs_W]
      exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ hg ho
  exact (resolve s hg ho).1

#print axioms Family.rep
#print axioms tree
end Ytosk.Inverse.Grove.Rise


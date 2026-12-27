import Inverse.NormalLimit
import Ytosk.V3T0OT
import Ytosk.V3StepOT

/-! # Repeated copies of a positive-index term after deleting a successor column -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
variable {a x y v b w u t p q : T} {r k d e i n s : Nat} {M L R A : Mat}

def many (M : Mat) (n : Nat) := (List.range n).flatMap (fun _ => M)
def state (a b : T) (r : Nat) (y : T) (n : Nat) := spArg a b (mulT (node r y) n)

theorem state_succ (a b : T) (r : Nat) (y : T) (n : Nat) :
    state a b r y (n+1) = feed a (state a b r y n) r y := by
  rw [state,mulT_succ',spArg_app];rfl

theorem Frame.succ_form (h : Frame a x b r (app y one)) :
    ∃ p, feed a b r (app y one) = app p (node r (app y one)) := by
  rcases step_cases (a := a) (b := b) h.child with h|⟨_,hh,_⟩
  · exact h
  exact (split_succ_lo_ne _ _ hh).elim

theorem Frame.repeated (h : Frame a x b r (app y one)) :
    cof (feed a b r (app y one)) = .omega ∧
    ∀ n, ∃ j, (j = n ∨ j = n+1) ∧
      fs (feed a b r (app y one)) (natT j) = state a b r y (n+1) := by
  obtain ⟨p,hp⟩ := h.succ_form
  have hc : cof (feed a b r (app y one)) = .omega := by
    rw [hp,cof_app _ (by simp [node])]; exact cof_succ_arg _ _
  refine ⟨hc,?_⟩
  intro n
  have eq (j : Nat) (he : fs (psi a (feed a b r (app y one)) z) (natT j) =
      psi a (state a b r y (n+1)) z) :
      fs (feed a b r (app y one)) (natT j) = state a b r y (n+1) := by
    rw [(omega_psi a hc _).2] at he; exact (psi.inj he).2.1
  have hy := ot_prefix h.child
  by_cases ht : b < app y one ∧ Om a < node r (app y one)
  · by_cases hh : b < y ∧ loP (idx r) y = z
    · exact ⟨n,.inl rfl,eq _ (t0_frame_swallow (n := n+1) (by omega) h.child hy ht hh.1 hh.2)⟩
    exact ⟨_,.inr rfl,eq _ (t0_frame_trig (by omega) h.parent h.child hy ht hh)⟩
  exact ⟨_,.inr rfl,eq _ (t0_frame_notrig _ h.ordered ht (fun q hq => summand_ge_of_app h.ordered hq))⟩

theorem Frame.state_ot (h : Frame a x b r (app y one)) (n : Nat) :
    isOT (psi a (state a b r y (n+1)) z) = true := by
  obtain ⟨hc,hh⟩ := h.repeated
  obtain ⟨j,_,he⟩ := hh n
  have ht := omega_psi a hc j
  rw [← he,← ht.2];exact (omega_ot h.parent ht.1 j).1

theorem Frame.state_stable (h : Frame a x b r (app y one)) (n : Nat) :
    ∃ j, (j = n+1 ∨ j = n+2) ∧ fs (feed a b r (app y one)) (natT j) = state a b r y (n+2) ∧
      Stable (feed a b r (app y one)) (state a b r y (n+2)) := by
  obtain ⟨j,hj,he⟩ := h.repeated.2 (n+1)
  refine ⟨j,hj,he,?_⟩
  obtain ⟨p,hp⟩ := h.succ_form
  have ho := isOT_arg h.parent
  rw [hp] at ho
  rw [← he,hp,fs_app _ (by simp [node]),node,fs_succ_arg]
  apply stable_level _ _ _ ho
  · rcases hj with rfl|rfl <;> simp [mulT]
  intro q hq
  exact ⟨y,summands_mulT ⟨_,_,rfl⟩ _ _ hq⟩

theorem Frame.again (h : Frame a x b r y) (hp : isOT (psi a (feed a (feed a b r y) r y) z) = true) :
    Frame a (app x (node r y)) (feed a b r y) r y := by
  have ordered : isOT (app (feed a b r y) (node r y)) = true := by
    apply isOT_app_of (isOT_arg h.parent) h.child
    intro q hq
    rcases step_cases (a := a) (b := b) h.child with ⟨p,he⟩|⟨he,hz,_⟩
    · have ho := isOT_arg h.parent
      rw [feed,he] at ho hq
      rw [summands_app] at hq
      rcases List.mem_append.mp hq with hq|hq
      · exact summand_ge_of_app ho hq
      rw [List.mem_singleton.mp hq];exact le_rfl
    rw [feed,he] at hq
    have hh := hiP_loP (idx r) y
    rw [show loP (idx r) y = z from hz,app_z_right] at hh
    rw [← hh] at hq
    exact (show node r y < Om (succ (idx r)) from psi_lt_om_iff.mpr (lt_succ_self _)).le.trans
      (le_of_not_gt (split_fst_ge _ _ _ hq))
  have hn : feed a b r y < y → Om a < node r y → False := by
    intro hb hu
    exact hb.not_ge (y_le_step h.child (fun _ hq => summand_ge_of_app h.ordered hq)
      (fun h' => hu.asymm (psi_lt_om_iff.mpr h')))
  refine ⟨h.child,hp,isOT_app_of h.raw h.child ?_,ordered,fun _ hl hu => (hn hl hu).elim,?_⟩
  · intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact summand_ge_of_app h.raw hq
    rw [List.mem_singleton.mp hq];exact le_rfl
  intro hz hl hu
  exact (hn (by rw [hz];exact hl) hu).elim


theorem Frame.each (h : Frame a x b r (app y one)) (n : Nat) :
    Frame a (app x (mulT (node r y) n)) (state a b r y n) r y := by
  induction n with
  | zero =>
    rw [mulT,app_z_right]
    have hp := h.state_ot 0
    rw [state_succ] at hp
    exact h.replace (ot_prefix h.child) (lt_succ_self _) hp
  | succ n ih =>
    rw [mulT_succ',← app_assoc,state_succ]
    exact ih.again (by rw [← state_succ,← state_succ];exact h.state_ot _)

theorem Run.repeat (hp : Run a d L x b) (h : Body (idx r) (d+1) R y)
    (hf : Frame a x b r (app y one)) (n : Nat) :
    Run a d (L ++ many (block r d R) n) (app x (mulT (node r y) n)) (state a b r y n) := by
  induction n with
  | zero => simpa [many,mulT,state]
  | succ n ih =>
    have he : many (block r d R) (n+1) = many (block r d R) n ++ block r d R := by
      simp [many,List.range_succ]
    rw [he,← List.append_assoc,mulT_succ',← app_assoc,state_succ]
    exact ih.join h (hf.each n)

theorem Outer.repeat (hp : Outer L x) (h : Body (idx r) 2 R y)
    (ho : isOT (node r y) = true) (n : Nat) :
    Outer (L ++ many (block r 1 R) n) (app x (mulT (node r y) n)) := by
  induction n with
  | zero => simpa [many,mulT]
  | succ n ih =>
    have he : many (block r 1 R) (n+1) = many (block r 1 R) n ++ block r 1 R := by
      simp [many,List.range_succ]
    rw [he,← List.append_assoc,mulT_succ',← app_assoc]
    exact ih.snoc h ho

/-- The bottom successor duplicates the entire last positive-index node. -/
def Tip (r d : Nat) (R : Mat) (y : T) : Prop :=
  ∃ L v, y = app v one ∧ Body (idx r) (d+1) L v ∧
    ∀ P n, expand (P ++ block r d R) n = P ++ many (block r d L) n

theorem Run.tip (h : Run (idx r) (d+1) R w u) (ht : Stack.Tree M x)
    (ho : isOT (app w x) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) :
    Tip r d (R ++ Groups.liftBy (d+1) M) (app u x) := by
  obtain ⟨_,hh⟩ := h.positive
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc] at ho ⊢
  refine ⟨_,_,rfl,⟨R,w,u,_,_,rfl,rfl,h,(ht.child hm 1).1,isOT_app_left ho⟩,?_⟩
  intro P n
  simpa [block,many,List.append_assoc] using duplicate (r := r) P hh ht hm hz n

def Repeating (a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  SuccPath y ∧ ∀ n, ∃ j R, (j = n+1 ∨ j = n+2) ∧
    Body a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, expand (P++M) (n+2) = P++R

theorem Tip.up (hp : Run a d L x b) (h : Tip r d R y) (hf : Frame a x b r y) :
    Repeating a d (L ++ block r d R) (feed a b r y) := by
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  refine ⟨SuccPath.step hf.child (.base (fun he => (show one ≠ z by decide) (app_eq_z he).2) (isSucc_succ _)),?_⟩
  intro n
  obtain ⟨j,hj,hh,hs⟩ := hf.state_stable n
  refine ⟨j,L++many (block r d Q) (n+2),hj,?_,by rw [hh];exact hs,?_⟩
  · rw [hh];exact (hp.repeat hv hf _).body
  intro P;rw [← List.append_assoc,he,List.append_assoc]

theorem Repeating.up (hp : Run a d L x b) (h : Repeating (idx r) (d+1) R y)
    (hf : Frame a x b r y) : Repeating a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, (j = n+1 ∨ j = n+2) ∧
      cof (feed a b r y) = .omega ∧ Body a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, expand (P++(L ++ block r d R)) (n+2) = P++Q := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.2 n
    obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.1.cof hs
    refine ⟨j,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
      by rw [hh];exact hs',?_⟩
    intro P
    have hh := he (P ++ L ++ [(d,r+1,0)])
    rw [List.append_assoc,List.append_assoc,List.singleton_append,List.append_assoc,List.append_assoc,List.singleton_append] at hh
    exact hh
  refine ⟨SuccPath.step hf.child (.arg h.1.ne_z' h.1.not_succ h.1),?_⟩
  intro n
  obtain ⟨j,Q,hj,_,hh⟩ := step n
  exact ⟨j,Q,hj,hh⟩

#print axioms Tip.up
#print axioms Repeating.up
end Ytosk.Inverse.Normal

import Inverse.Flights

/-! # Expanding a last marker, and propagating its fundamental sequence -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)


def Increasing (y : T) := StrictMono fun n => fs y (natT n)

theorem Increasing.up (h : Increasing y) (hc : cof y = .omega) (p : T) (r : Nat) :
    Increasing (app p (node r y)) := by
  intro i j hij
  dsimp only
  rw [fs_app _ (by simp [node]),fs_app _ (by simp [node]),node,
    (omega_psi _ hc _).2,(omega_psi _ hc _).2]
  exact (app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h hij⟩))

theorem fs_W (n : Nat) : fs Lift.W (natT n) = Om (natT n) := by
  change Om (fs wT (natT n)) = _
  congr 1
  rw [show fs wT (natT n) = mulT one n from fs_succ_arg z z n]
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (psi z z) ih

theorem grow : Increasing Lift.W := by
  intro i j hij
  dsimp only
  rw [fs_W,fs_W]
  exact psi_lt_psi_z_iff.mpr (.inl (Strip.mono hij))

theorem pile_cof (k : Nat) : cof (pile (k+1)) = .omega := by
  rw [pile,mulT_succ',cof_app _ (by decide)];rfl

theorem pile_fs (k n : Nat) : fs (pile (k+1)) (natT n) = app (pile k) (Om (natT n)) := by
  rw [pile,mulT_succ',fs_app _ (by decide),fs_W]

theorem pile_inc (k : Nat) : Increasing (pile (k+1)) := by
  intro i j hij
  dsimp only
  rw [pile_fs,pile_fs]
  exact (app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inl (Strip.mono hij)))

theorem trail_piece (g : T) (d r k n : Nat) :
    Piece g r d (trail d r k (n+1) 0) (fs (pile (k+1)) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := trail_run g (idx r) (r := r+1) (d := d+1) (isOT_natT _) (Strip.mono (by omega))
    (run_tags g _ r k) (Nat.zero_le _) n
  have ht : trail d r k (n+1) 0 = band d (r+1) k ++ trail (d+1) (r+1) k n 0 := by
    rw [trail,flight_next,trail,List.append_assoc,show d+1+n = d+(n+1) by omega,
      show r+1+1+n = r+1+(n+1) by omega]
  rw [ht,pile_fs,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,ledge_ot (isOT_natT _) (Nat.zero_le _) _⟩

def Between (M R : Mat) (n : Nat) := ∃ U V : Mat,
  R = expand M (n+1) ++ U ∧ expand M (n+2) = R ++ V

theorem between_trail (A : Mat) (d r k n : Nat) :
    Between (A ++ band d (r+1) (k+1)) (A ++ trail d r k (n+1) 0) n := by
  refine ⟨band (d+(n+1)) (r+1+(n+1)) 0, tags (d+(n+1)+1) (r+1+(n+1)) k,?_,?_⟩
  · rw [expand_band,List.append_assoc];rfl
  rw [expand_band,flight_end]
  simp [trail,band,tags]

structure Wall (g a : T) (d : Nat) (M : Mat) (y : T) : Prop where
  limit : cof y = .omega
  inc : Increasing y
  move : ∀ n, ∃ j R, n < j ∧ Body g a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, Between (P ++ M) (P ++ R) n

theorem wall (hr : Run g a d L x b) (hf : Link a x b r (pile (k+1))) :
    Wall g a d (L ++ band d (r+1) (k+1)) (feed a b r (pile (k+1))) := by
  have hpi : Pile (pile (k+1)) := ⟨_,rfl⟩
  have hh := hf.below hpi.mass
  have he : feed a b r (pile (k+1)) = app b (node r (pile (k+1))) := by
    apply hh.append
    by_cases hb : b = z
    · right
      exact (le_of_not_gt (fun ha => ((hf.plain hb ha).not_ge hpi.ge))).eq_or_lt.imp Eq.symm id
    exact .inl hb
  rw [he]
  have hc : cof (pile (k+1)) = .omega := pile_cof k
  have hc' : cof (app b (node r (pile (k+1)))) = .omega := by
    rw [cof_app _ (by simp [node])];exact (omega_psi _ hc 0).1
  refine ⟨hc',(pile_inc k).up hc b r,?_⟩
  intro n
  let j := r+n+2
  have hj : n < j := by unfold j;omega
  obtain ⟨R,w,hq,hu,ho⟩ := trail_piece g d r k n
  have he' : fs (app b (node r (pile (k+1)))) (natT j) = app b (node r (fs (pile (k+1)) (natT j))) := by
    rw [fs_app _ (by simp [node]),node,(omega_psi _ hc _).2];rfl
  have hl := (omega_ot hpi.ot hc j).2
  change fs (pile (k+1)) (natT j) < _ at hl
  have ht : feed a b r (fs (pile (k+1)) (natT j)) = app b (node r (fs (pile (k+1)) (natT j))) := by
    apply step_append ho (Normal.smaller hh.ordered ho hl)
    intro hv h'
    have hz : Om a < node r (pile (k+1)) := lt_trans (show Om a < node r (fs (pile (k+1)) (natT j)) from h')
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩))
    by_cases hb : b = z
    · rcases psi_lt_psi_z_iff.mp hz with ha|⟨ha,_⟩
      · exact ((hf.plain hb ha).not_ge hpi.ge).elim
      obtain ⟨hh',hu⟩ := hh.first hb ((z_le _).trans_lt (show z < Lift.W by decide) |>.trans_le hpi.ge) hz ha
      rw [hb]
      exact prefc_of_le hh' hu ((z_le _).lt_of_ne (Normal.omega_pos hc (r+n+1)).symm) hl.le
    obtain ⟨hh',hu⟩ := hh.high hb (lt_trans hv hl) hz
    exact prehi_of_lt hh' hu hv hl
  have hp := hf.parent
  rw [he] at hp
  have hg := (omega_ot hp (omega_psi _ hc' 0).1 j).1
  rw [(omega_psi _ hc' _).2,he',← ht] at hg
  refine ⟨j,L++trail d r k (n+1) 0,hj,?_,?_,?_⟩
  · rw [he',← ht,hq]
    exact (hr.attach hu (hf.replace ho hl hg)).body
  · rw [he'];exact Normal.stable_node hh.ordered _
  intro P;rw [← List.append_assoc,← List.append_assoc];exact between_trail ..

theorem Wall.up (hp : Run g a d L x b) (h : Wall g (idx r) (d+1) R y)
    (hf : Link a x b r y) : Wall g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, n < j ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, Between (P++(L ++ block r d R)) (P++Q) n := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.move n
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.limit hs
      refine ⟨j+1,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
        by rw [hh];exact hs',?_⟩
      intro P
      have hv := he (P ++ L ++ [(d,r+1,0)])
      rw [List.append_assoc,List.append_assoc,List.singleton_append,List.append_assoc,List.append_assoc,List.singleton_append] at hv
      exact hv
  obtain ⟨_,_,_,hc,_⟩ := step 0
  refine ⟨hc,?_,?_⟩
  · rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he];exact h.inc.up h.limit p r
    rw [feed,he];exact h.inc
  intro n
  obtain ⟨j,Q,hj,_,hh⟩ := step n
  exact ⟨j,Q,hj,hh⟩

#print axioms wall
#print axioms Wall.up
end Ytosk.Inverse.Mountain

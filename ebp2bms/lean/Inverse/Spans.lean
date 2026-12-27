import Inverse.MountainWall

/-! # Staircases of repeated sequences of loaded markers -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
variable {L S : Cargo}

open Normal (feed Frame omega_ot omega_psi)
variable {g : T}

def shelf (L : Cargo) (r : Nat) (S : Cargo) := app (weight L) (Levels.node r (weight S))

theorem shelf_gt (L : Cargo) (r : Nat) (S : Cargo) : weight L < shelf L r S :=
  lt_app_of (by simp [Levels.node])

theorem Bundle.order (hb : Bundle L) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight L) (Levels.node r y)) = true := by
  apply isOT_app_of hb.ot ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem Bundle.shelf_ot (h : Bundle L) (ha : isOT (psi a (weight L) z) = true)
    (hle : S = [] ∨ S = L) (r : Nat) :
    isOT (psi a (shelf L r S) z) = true := by
  have hs : Bundle S := by rcases hle with rfl|rfl;exact .nil;exact h
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order r (hs.node r),rfl,z_le _,?_⟩
  intro q hq
  rw [shelf,comps_app] at hq
  refine lt_of_le_of_lt ?_ (shelf_gt L r S)
  rcases List.mem_append.mp hq with hv|hv
  · exact (comps_lt ha _ hv).le
  rw [Levels.node,comps] at hv
  simp only [List.mem_append,comps,List.not_mem_nil,or_false] at hv
  split at hv
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl|hh|hh
  · rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  · rcases hle with rfl|rfl
    · contradiction
    exact (comps_lt ha _ hh).le
  rw [comps_natT _ _ (comps_mono (z_le _) hh)];exact z_le _

theorem Bundle.link (h : Bundle L) (ha : isOT (psi a (weight L) z) = true)
    (hle : S = [] ∨ S = L) (r : Nat) :
    Link a (weight L) (weight L) r (weight S) ∧ feed a (weight L) r (weight S) = shelf L r S := by
  have hl : weight S ≤ weight L := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : Bundle S := by rcases hle with rfl|rfl;exact .nil;exact h
  have ho := hs.node r
  have ht := h.order r ho
  have he : feed a (weight L) r (weight S) = shelf L r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact h.shelf_ot ha hle _,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem shelf_cut (hr : r < s) : cut (idx (r+1)) (shelf L s S) = shelf L s S := by
  have hh : AllGe (idx (r+1)) (shelf L s S) := by
    apply allGe_of_summands
    intro q hq
    rw [shelf,summands_app] at hq
    rcases List.mem_append.mp hq with h|h
    · exact (lt_of_lt_of_le (Normal.small_node (r+1) z) (weight_mem h)).asymm
    rw [List.mem_singleton.mp h]
    exact fun h => (Strip.mono.monotone (show r+1+1 ≤ s+1 by omega)).not_gt (psi_lt_om_iff.mp h)
  simpa using cut_app (d := z) (by trivial) hh

theorem Bundle.erase (h : Bundle L) (ha : isOT (psi a (weight L) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = L) :
    Link a (weight L) (weight L) r (shelf L s S) ∧ feed a (weight L) r (shelf L s S) = shelf L s S := by
  have hh := h.shelf_ot (a := idx r) (h.node _) hle s
  have he : feed a z r (shelf L s S) = shelf L s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt L s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf L s S) z) (psi (idx r) (shelf L s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := h.shelf_ot ha hle s
  have hf : Frame a (weight L) z r (shelf L s S) := ⟨hh,he.symm ▸ hv,h.order r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt L s S)).trans he⟩
  by_cases hn : L = []
  · subst L;exact ⟨fun _ _ => Normal.small_node _ _,.inl hf⟩
  have hp := h.mass hn
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩

def span (d r : Nat) (L : Cargo) (n : Nat) (S : Cargo) :=
  rises d (r+1) L n ++ unitRow (d+n) (r+1+n) S

theorem span_next (d r : Nat) (L : Cargo) (n : Nat) (S : Cargo) :
    span d r L (n+1) S = unitRow d (r+1) L ++ span (d+1) (r+1) L n S := by
  rw [span,rises_next,span,List.append_assoc,show d+1+n = d+(n+1) by omega,
    show r+1+1+n = r+1+(n+1) by omega]

theorem Bundle.run (h : Bundle L) (ha : isOT (psi a (weight L) z) = true) (hl : a < idx r)
    (hp : Run g a d A (weight L) (weight L)) (hle : S = [] ∨ S = L) (n : Nat) :
    ∃ x, Run g a d (A ++ span d r L n S) x (shelf L (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.link ha hle r
    have hs : Bundle S := by rcases hle with rfl|rfl;exact .nil;exact h
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach (.mark hs) hf⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (h.node r) (Strip.mono (by omega)) (.mark h)
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase ha hl (show r < r+(n+1) by omega) hle
    rw [← he,span_next]
    exact ⟨_,hp.attach hx hf⟩


theorem mass_inc (x : T) : Increasing (app x Lift.W) := by
  intro i j hij
  dsimp only
  rw [fs_app _ (by decide),fs_app _ (by decide)]
  exact (app_lt_app_left_iff _).mpr (grow hij)

theorem Bundle.piece (h : Bundle L) (g : T) (d r n : Nat) :
    Piece g r d (span d r L (n+1) []) (fs (app (weight L) Lift.W) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := h.run (a := idx r) (r := r+1) (d := d+1) (g := g) (h.node r)
    (Strip.mono (by omega)) (.mark h) (.inl rfl) n
  rw [span_next,fs_app _ (by decide),fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,h.shelf_ot (h.node _) (.inl rfl) _⟩

theorem Bundle.between (h : Bundle L) (A : Mat) (d r n : Nat) :
    Between (A ++ unitRow d (r+1) L ++ [(d+1,r+2,1)]) (A ++ span d r L (n+1) []) n := by
  refine ⟨unitRow (d+(n+1)) (r+1+(n+1)) [], row (d+(n+1)+1) (r+1+(n+1)) L,?_,?_⟩
  · rw [expand_rises _ _ _ _ h.sound,List.append_assoc];rfl
  rw [expand_rises _ _ _ _ h.sound,rises_end]
  simp [span,unitRow,row]

theorem Bundle.wall {B : Mat} (h : Bundle L) (hr : Run g a d B x b) (hf : Link a x b r (app (weight L) Lift.W)) :
    Wall g a d (B ++ (unitRow d (r+1) L ++ [(d+1,r+2,1)])) (feed a b r (app (weight L) Lift.W)) := by
  have ht : weight (L++[([],z)]) = app (weight L) Lift.W := weight_snoc ..
  have hb : Bundle (L++[([],z)]) := by
    refine ⟨?_,by rw [ht];exact isOT_arg hf.child⟩
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.sound _ hq
    rw [List.mem_singleton.mp hq];exact Normal.empty_tree
  have hpi : Mass (app (weight L) Lift.W) := ht ▸ hb.mass (by simp)
  have hh := hf.below hpi
  have he : feed a b r (app (weight L) Lift.W) = app b (Levels.node r (app (weight L) Lift.W)) := by
    apply hh.append
    by_cases hb : b = z
    · right
      exact (le_of_not_gt (fun ha => ((hf.plain hb ha).not_ge hpi.ge))).eq_or_lt.imp Eq.symm id
    exact .inl hb
  rw [he]
  have hc : cof (app (weight L) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have hc' : cof (app b (Levels.node r (app (weight L) Lift.W))) = .omega := by
    rw [cof_app _ (by simp [Levels.node])];exact (omega_psi _ hc 0).1
  refine ⟨hc',(mass_inc _).up hc b r,?_⟩
  intro n
  let j := r+n+2
  have hj : n < j := by unfold j;omega
  obtain ⟨R,w,hq,hu,ho⟩ := h.piece g d r n
  have he' : fs (app b (Levels.node r (app (weight L) Lift.W))) (natT j) = app b (Levels.node r (fs (app (weight L) Lift.W) (natT j))) := by
    rw [fs_app _ (by simp [Levels.node]),Levels.node,(omega_psi _ hc _).2];rfl
  have hl := (omega_ot hpi.ot hc j).2
  change fs (app (weight L) Lift.W) (natT j) < _ at hl
  have ht : feed a b r (fs (app (weight L) Lift.W) (natT j)) = app b (Levels.node r (fs (app (weight L) Lift.W) (natT j))) := by
    apply step_append ho (Normal.smaller hh.ordered ho hl)
    intro hv h'
    have hz : Om a < Levels.node r (app (weight L) Lift.W) := lt_trans (show Om a < Levels.node r (fs (app (weight L) Lift.W) (natT j)) from h')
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
  refine ⟨j,B++span d r L (n+1) [],hj,?_,?_,?_⟩
  · rw [he',← ht,hq]
    exact (hr.attach hu (hf.replace ho hl hg)).body
  · rw [he'];exact Normal.stable_node hh.ordered _
  intro P;rw [← List.append_assoc,← List.append_assoc,← List.append_assoc];exact h.between ..

#print axioms Bundle.wall
end Ytosk.Inverse.Mountain

import Inverse.LevelGaps

/-! # Undoing the intermediate normalizations on (110)(220)...(nn0) -/
namespace Ytosk.Inverse.Levels
open T Forest Graft Groups
open Woods (list split_children)
open Stack (Tree Roots)
open Principal (standard)
variable {P N M L : Mat} {d r i p n s : Nat} {x y b : T} {ρ : Valn}

/-- The summands read inside any larger matrix, before applying the enclosing psi. -/
structure Records (d : Nat) (M : Mat) (x : T) : Prop where
  shape : ∃ t, Word d M t
  ot : isOT x = true
  read : ∀ {N : Mat} {i p : Nat} {ρ : Valn}, Window N d i M → Seat N p d i →
    SInvX N → Cons N ρ → FinitePath N ρ p →
    (list N p i (i+M.length)).map (cnt N ρ p) = summands x ∧
    ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k

theorem record (h : Word d M x) (ho : isOT x = true) : Records d M x :=
  ⟨⟨_,h⟩,ho,fun hw ha hs hc hf => read h hw ha hs hc hf ho⟩

theorem Records.node (h : Records (d+1) M x) (he : sf (Levels.node r x) = Levels.node r y)
    (ho : isOT (Levels.node r y) = true) : Records d ((d,r+1,0)::M) (Levels.node r y) := by
  obtain ⟨t,hw⟩ := h.shape
  refine ⟨⟨_,hw.single r⟩,ho,?_⟩
  intro N i p ρ hg ha hs hc hf
  have ht := hg.size
  rw [List.length_cons] at ht
  have hi : i < N.length := by omega
  have h' : Window N d i ((d,r+1,0)::(M++[])) := by simpa
  obtain ⟨hx,h₁,h₂⟩ := h'.cons (Word.nil d)
  have hp := ha.child hs hi hx
  have hu := ha.plain hs hi hx (h₁.next_clean hw)
  have hpv := finite_child ha hc hs hf hi hx hu
  obtain ⟨hl,hl'⟩ := h.read h₁ hp hs hc hpv
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col hx]; rfl
    have hh : sumN (summands x) = x := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := x) (by simpa [sumN_nil] using h.ot)
    have he' := list_cons h' hw (Word.nil d) hs ha
    rw [List.append_nil] at he'
    rw [he',List.map_cons,Lift.clean (e2_of_col hx),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,hl,hh]
    have hz := (Levels.read (Word.nil d) h₂ (h'.tail_seat hw (Word.nil d) ha) hs hc hf rfl).1
    rw [hz]
    exact congrArg (fun u => [u]) he
  intro j k hj hj' hu'
  rw [List.length_cons] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  exact Nat.le_of_lt (hl' _ _ hj (by omega) hu')

theorem Records.roots (h : Records 1 M x) (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hm : M ≠ []) (hs : standard (P ++ M)) (ht : isOT (psi z (app b x) z) = true) :
    Snoc.arg (P ++ M) = app b x ∧ Roots (P ++ M) (psi z (app b x) z) := by
  obtain ⟨t,hw⟩ := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic hw hi hm (by simpa [Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hx : isOT (app (sumN (Graft.terms P)) x) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [he]; exact isOT_arg ht
  have hv' : Snoc.arg (P ++ M) = app b x := by
    unfold Snoc.arg
    rw [split_children,List.map_append,hsuf,hh,← he]; exact fold hx
  refine ⟨hv',?_⟩
  have hat := hw.atomic s.atomic
  have hr := Snoc.root_formula hat hs.1 hs.2 (by rw [hv']; exact isOT_arg ht)
  have hn := s.normal
  rw [he] at hn
  rw [hv',spArg_app,hn,← sp_eq_spArg,sp_fold _ _ ht] at hr
  rw [← hr]
  exact Forest.atom (consistent hs.1 hs.2) hat hs.1 hs.2 (by rw [hr]; exact ht)

theorem erase (h : r < s) (hp : z < y) (hc : cut (idx (s+1)) y = y)
    (ho : isOT (node s y) = true) : sf (node r (node s y)) = node r y := by
  have hl : lt (Om (idx r)) (node s y) = true :=
    psi_lt_psi.mpr (.inl (show idx r < idx s from idx_lt (by omega : r+1 < s+1)))
  change sf (psi (idx r) (node s y) z) = _
  rw [sf,sf_ot (show isOT (idx r) = true from isOT_natT _),sf_ot ho,sf,add_z_right]
  rw [node,sp,if_pos ⟨hp,hl⟩,show add (idx s) one = idx (s+1) from nat_succ _,hc]
  dsimp only
  rw [sub,if_neg (show ¬ lt (psi (idx s) y z) (psi (idx s) y z) = true from lt_irrefl' _),sub,add_z_right,sp]; rfl

theorem comps_Om (u : T) (n : Nat) : ∀ g ∈ comps u (Om (natT n)), g = z := by
  intro g hg
  simp only [Om,comps,List.append_nil] at hg
  split at hg
  · contradiction
  rcases List.mem_cons.mp hg with h|h
  · exact h
  exact comps_natT n g h

theorem node_ot (r n : Nat) : isOT (node r (Om (natT n))) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_natT _,isOT_om.mpr (isOT_natT n),rfl,z_le _,?_⟩
  intro g hg
  rw [comps_Om _ _ g hg]
  exact z_lt_psi _ _ _

theorem cut_Om (h : s+2 ≤ n) : cut (idx (s+1)) (Om (natT n)) = Om (natT n) := by
  have hl : idx (s+1) ≤ natT n := Strip.mono.monotone h
  rw [Om,cut,cut,if_neg (fun he => ?_)]
  rcases psi_lt_psi.mp he.2 with hh|⟨_,hh⟩|⟨_,_,hh⟩
  · exact hl.not_gt hh
  · exact lt_irrefl _ hh
  exact lt_irrefl _ hh


def flight (r n : Nat) : Mat := (List.range n).map (fun j => (r+1+j,r+1+j,0))

theorem flight_succ (r n : Nat) : flight r (n+1) =
    (r+1,r+1,0)::flight (r+1) n := by
  simp [flight,List.range_succ_eq_map,Function.comp_def,Nat.add_left_comm,Nat.add_comm]

theorem flight_read (r n : Nat) :
    Records (r+1) (flight r (n+2)) (node r (Om (natT (r+n+2)))) := by
  induction n generalizing r with
  | zero =>
    rw [flight_succ,flight_succ]
    exact record (((Word.nil (r+3)).single (r+1)).single r) (node_ot _ _)
  | succ n ih =>
    rw [flight_succ]
    have hh := ih (r+1)
    rw [show r+1+n+2 = r+(n+1)+2 by omega] at hh
    exact hh.node (erase (by omega) (z_lt_psi _ _ _) (cut_Om (by omega)) hh.ot) (node_ot _ _)

theorem stairs_read (n : Nat) : Records 1 (stairs (n+2)) (Low.part (Om (natT (n+2)))) := by
  have h := flight_read 0 n
  rw [Nat.zero_add n] at h
  exact h

theorem stairs_ot (h : Gaps.High P) (n : Nat) :
    isOT (Low.val (Snoc.arg P) (Om (natT (n+2)))) = true := by
  let b := Snoc.arg P
  let t := Om (natT (n+2))
  have h₀ : isOT (Low.part t) = true := node_ot 0 _
  have hy : t < b := lt_of_lt_of_le (psi_lt_psi.mpr (.inl (show natT (n+2) < wT from
    psi_lt_psi.mpr (.inr (.inl ⟨rfl,by decide⟩))))) h.large
  have ht : isOT (app b (Low.part t)) = true :=
    isOT_app_of h.base.seed.argOT h₀ (h.big _)
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt h.base.seed.tree.data.2.2.ot g h').trans_le (le_app_self _ _)
  apply lt_of_lt_of_le _ (le_app_self _ _)
  suffices g = t ∨ g = z by
    rcases this with rfl|rfl
    · exact hy
    exact (z_le _).trans_lt hy
  change g ∈ t :: (comps z t ++ comps z one) ++ [] at h'
  rw [List.append_nil,List.mem_cons,List.mem_append] at h'
  exact h'.imp_right (fun hh => hh.elim (comps_Om z _ g) (comps_natT 1 g))

theorem stairs_std (h : Gaps.High P) (n : Nat) : standard (P ++ stairs n) := by
  rw [← stairs_eq]
  exact ⟨.exp _ h.next.1,expand_ne_SRO h.next.1 _⟩

theorem stairs_roots (h : Gaps.High P) (n : Nat) :
    Snoc.arg (P ++ stairs (n+2)) = app (Snoc.arg P) (Low.part (Om (natT (n+2)))) ∧
    Roots (P ++ stairs (n+2)) (Low.val (Snoc.arg P) (Om (natT (n+2)))) :=
  (stairs_read _).roots h.base.seed rfl (by simp [stairs]) (stairs_std h _) (stairs_ot h _)

theorem stairs_value (h : Gaps.High P) (n : Nat) :
    evaluate (P ++ stairs (n+2)) = Low.val (Snoc.arg P) (Om (natT (n+2))) := by
  have hs := stairs_std h (n+2)
  exact (stairs_roots h n).2.value hs.1 hs.2

#print axioms stairs_value
end Ytosk.Inverse.Levels

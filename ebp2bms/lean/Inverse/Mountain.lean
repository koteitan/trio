import Inverse.LoadOrder
/-! # Forests with a marker at any finite level, and normalization at every node -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)

section
open Woods (list)
open Badge (block_layout split_window next_clean list_cons tail_seat marker_floor)

theorem plain_cons (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (he' : sf (Levels.node r a) = Levels.node r c)
    (ho : isOT (app (Levels.node r c) b) = true) :
    Reading d ((d,r+1,0)::(L++R)) (app (Levels.node r c) b) := by
  have hl := hl'.shape
  have hr := hr'.shape
  refine ⟨block_layout r hl.lower hr,ho,?_⟩
  intro N i p ρ h ha hs hc hf
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hs hi he
  have hu := ha.plain hs hi he (next_clean h₁ hl)
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨ul,vl⟩ := hl'.read h₁ hp hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl.lower hr ha) hs hc hf
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (summands a) = a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := a) (by simpa [sumN_nil] using hl'.ot)
    unfold Levels.node at he'
    rw [Badge.list_cons h hl.lower hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he']; rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+L.length) with hh|hh
  · exact Nat.le_of_lt (vl _ _ hj hh hu')
  have := vr _ _ hh (by omega) hu'
  omega


theorem tag_cons {S : Cargo} (hsu : Bundle S) (hl' : Reading (d+1) L a) (hr' : Reading d R b)
    (ht' : isOT (app (weight S) a) = true) (he' : sf (node r (app (weight S) a)) = node r c)
    (ho : isOT (app (node r c) b) = true) :
    Reading d (block r d (row (d+1) (r+1) S ++ L) ++ R) (app (node r c) b) := by
  by_cases hn : S = []
  · subst S; exact plain_cons hl' hr' he' ho
  have hl : Floor (d+1) (row (d+1) (r+1) S ++ L) := fun hi => row_floor hl'.shape _ _ hi
  have hr := hr'.shape
  change Reading d ((d,r+1,0)::((row (d+1) (r+1) S ++ L)++R)) _
  refine ⟨block_layout r hl hr,ho,?_⟩
  intro N i p ρ h ha hs hc hf
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := split_window h hr
  have hi : i < N.length := by omega
  have hp := ha.child hs hi he
  have hj : col N (i+1) = (d+1,r+2,1) := by
    cases S with
    | nil => contradiction
    | cons m S =>
      exact h₁.col_at (by simp [row,box] : 0 < (row (d+1) (r+1) (m::S) ++ L).length)
  have hu : upg N i = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hq
    obtain ⟨_,_,_,he',hh⟩ := upg_spec hq
    rcases hh with rfl|⟨hh,_⟩
    · have := e1_of_col he'
      rw [e1_of_col hj,e1_of_col he] at this;omega
    have := e2_of_col he'
    rw [hp.clean _ hh] at this;omega
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨ul,vl⟩ := row_read hl' hsu.sound hsu.ot h₁ hp he (fun _ h => .inl (Nat.succ.inj h).symm) hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (tail_seat h hl hr ha) hs hc hf
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (summands (app (weight S) a)) = app (weight S) a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := app (weight S) a) (by simpa [sumN_nil] using ht')
    unfold node at he'
    rw [Badge.list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he'];rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+((row (d+1) (r+1) S ++ L).length)) with hh|hh
  · exact Nat.le_of_lt (vl _ _ hj hh hu')
  have := vr _ _ hh (by simp at hh ⊢;omega) hu'
  omega

end

inductive Raw (g : T) (d : Nat) : T → Mat → T → Prop
  | root {M : Mat} {x : T} : Reading d M x → Raw g d z M (app g x)
  | nil {r : Nat} {M : Mat} {x : T} : Reading d M x → Raw g d (idx r) M x
  | mark {r : Nat} {S : Cargo} {M : Mat} {x : T} : Bundle S → Reading d M x → Raw g d (idx r) (row d (r+1) S ++ M) (app (weight S) x)

theorem Raw.cons (h : Raw g (d+1) (idx r) L x) (hr : Reading d R t)
    (hx : isOT x = true) (he : sf (node r x) = node r y)
    (ho : isOT (app (node r y) t) = true) :
    Reading d (block r d L ++ R) (app (node r y) t) := by
  generalize hh : idx r = a at h
  cases h with
  | root => simp [idx,natT] at hh
  | @nil s _ _ hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    exact plain_cons hg hr he ho
  | @mark s _ _ _ hb hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    exact tag_cons hb hg hr hx he ho

inductive Run (g : T) : T → Nat → Mat → T → T → Prop
  | nil {r d : Nat} : Run g (idx r) d [] z z
  | mark {r d : Nat} {S : Cargo} : Bundle S → Run g (idx r) d (row d (r+1) S) (weight S) (weight S)
  | root {d : Nat} : isOT (psi z g z) = true → Run g z d [] g g
  | snoc {a x b w u v : T} {r d : Nat} {L R M : Mat} :
      Run g a d L x b → Run g (idx r) (d+1) R w u → Tree M v →
      isOT (app w v) = true → Link a x b r (app u v) →
      Run g a d (L ++ (d,r+1,0)::(R ++ liftBy (d+1) M))
        (app x (node r (app u v))) (feed a b r (app u v))

theorem Run.ot (h : Run g a d L x b) : isOT x = true := by
  cases h with
  | nil => rfl
  | mark hh => exact hh.ot
  | root ho => exact isOT_arg ho
  | snoc _ _ _ _ he => exact he.raw

def Before (g a : T) (d : Nat) (L : Mat) (x : T) :=
  ∀ {M y}, Reading d M y → isOT (app x y) = true → Raw g d a (L++M) (app x y)

theorem Run.read (h : Run g a d L x b) : Before g a d L x ∧ spArg a z x = b := by
  induction h with
  | nil => exact ⟨fun h _ => .nil h,rfl⟩
  | @mark r d S hb =>
    refine ⟨fun h _ => .mark hb h,?_⟩
    have he := sp_fold (weight S) z (hb.node r)
    rw [sp_eq_spArg] at he
    exact (psi.inj he).2.1
  | root ho =>
    refine ⟨fun h _ => .root h,?_⟩
    have he := sp_fold g z ho
    rw [sp_eq_spArg] at he
    exact (psi.inj he).2.1
  | @snoc a x b w u v r d L R M _ _ ht ho hf ih ih' =>
    refine ⟨?_,by rw [spArg_app,ih.2];rfl⟩
    intro N t hn hv
    rw [app_assoc] at hv
    rw [List.append_assoc,app_assoc]
    have hu := ih'.1 (Badge.ground ht _) ho
    have he := normalize r ho
    have hh := sp_fold v u hf.child
    rw [sp_eq_spArg] at hh
    rw [spArg_app,ih'.2,(psi.inj hh).2.1] at he
    exact ih.1 (hu.cons hn ho he (isOT_app_right hv)) hv

def Body (g a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  ∃ L x b N v, M = L ++ liftBy d N ∧ y = app b v ∧
    Run g a d L x b ∧ Tree N v ∧ isOT (app x v) = true

theorem Run.body (h : Run g a d L x b) : Body g a d L b :=
  ⟨L,x,b,[],z,by simp [lift_nil],by simp,h,empty_tree,by simpa using h.ot⟩

theorem Body.raw (h : Body g a d L b) (ho : isOT (psi a b z) = true) :
    ∃ x, Raw g d a L x ∧ isOT x = true ∧ spArg a z x = b := by
  obtain ⟨_,_,u,_,v,rfl,rfl,hr,ht,hv⟩ := h
  refine ⟨_,hr.read.1 (Badge.ground ht _) hv,hv,?_⟩
  have hh := sp_fold v u ho
  rw [sp_eq_spArg] at hh
  rw [spArg_app,hr.read.2,(psi.inj hh).2.1]

theorem Raw.floor (h : Raw g d a L x) : Floor d L := by
  cases h with
  | nil h | root h => exact h.shape.lower
  | mark _ h => exact fun hi => row_floor h.shape _ _ hi

theorem Run.floor (h : Run g a d L x b) : Floor d L := by
  have hh := h.read.1 (Badge.ground empty_tree _) (by simpa using h.ot)
  rw [lift_nil,List.append_nil,app_z_right] at hh
  exact fun {_} hi => hh.floor hi


theorem Run.attach (h : Run g a d L x b) (h' : Run g (idx r) (d+1) R w u)
    (hf : Link a x b r u) :
    Run g a d (L ++ (d,r+1,0)::R) (app x (node r u)) (feed a b r u) := by
  simpa [lift_nil] using h.snoc h' empty_tree (by simpa using h'.ot) (by simpa using hf :
    Link a x b r (app u z))

theorem Run.join (hp : Run g a d L x b) (h : Body g (idx r) (d+1) M y) (hf : Link a x b r y) :
    Run g a d (L ++ block r d M) (app x (node r y)) (feed a b r y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := h
  exact hp.snoc hr ht hv hf

def Rep (P : Mat) (g : T) (N : Mat) (t : T) : Prop :=
  ∃ M y, Body g z 1 M y ∧ N = P ++ M ∧ t = psi z y z

theorem Body.empty (h : Body g z d [] y) : y = g := by
  obtain ⟨_,_,_,_,v,he,rfl,hr,ht,_⟩ := h
  obtain ⟨hl,hm⟩ := List.append_eq_nil_iff.mp he.symm
  have hv := congrArg List.length hm
  rw [Groups.lift_length,List.length_nil] at hv
  have he : v = z := by rw [← ht.eval,List.length_eq_zero_iff.mp hv];rfl
  rw [he,app_z_right]
  cases hr with
  | root => rfl
  | snoc => simp at hl

theorem Rep.data (h : Rep P g N t) (s : After.Base P g) (hs : standard N)
    (ho : isOT t = true) : Atomic N ∧ isOT (Snoc.arg N) = true ∧ Roots N t := by
  obtain ⟨M,y,hg,rfl,rfl⟩ := h
  by_cases hm : M = []
  · subst M
    rw [List.append_nil,hg.empty]
    exact ⟨s.seed.atomic,s.seed.argOT,s.seed.tree.data.2.2⟩
  obtain ⟨_,hr,hx,he⟩ := hg.raw ho
  cases hr with
  | root hr =>
    have ha := hr.shape.atomic s.seed.atomic
    have hv := hr.raw s.seed s.eq hm hs hx
    have ht : isOT (Snoc.arg (P++M)) = true := hv.symm ▸ hx
    refine ⟨ha,ht,?_⟩
    have hh := Snoc.root_formula ha hs.1 hs.2 ht
    rw [hv,he] at hh
    rw [← hh]
    exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hh];exact ho)

#print axioms Rep.data
end Ytosk.Inverse.Mountain

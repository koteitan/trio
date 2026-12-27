import Inverse.ArchCopies

/-! # Nested columns with mixed initial segments -/
namespace Ytosk.Inverse.Arch
open Fan (to_node mass_one sky_eq)
open Weak.Upper (threshold)
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat}{m : Count} {A B C L R M N P : Mat}
variable {S U : Cargo}

inductive Raw (g : T) (d : Nat) : T → Mat → T → Prop
  | root {M : Mat} {x : T} : Reading d M x → Raw g d z M (app g x)
  | nil {r : Nat} {M : Mat} {x : T} : Reading d M x → Raw g d (idx r) M x
  | sky {M : Mat} {x : T} : Reading d M x → Raw g d wT M x
  | ridgeCase {r : Nat}{m : Count}{k : Nat} {M : Mat} {x : T} : Reading d M x → Raw g d (idx r) (face d r m k ++ M) (app (snow m k) x)
  | peak {r : Nat}{m : Count} {M : Mat} {x : T} : Reading d M x → Raw g d (idx r) (chain d (r+1) (inc m) ++ M) (app (peak m (r+1)) x)
  | mark {r : Nat}{m : Count} {S : Cargo} {M : Mat} {x : T} : Packet m r S → allowed m S → Reading d M x →
      Raw g d (idx r) (train d (r+1) m S ++ M) (app (cost m S) x)

theorem Raw.cons (h : Raw g (d+1) (idx r) L x) (hr : Reading d R t)
    (hx : isOT x = true) (he : sf (node r x) = node r y)
    (ho : isOT (app (node r y) t) = true) :
    Reading d (block r d L ++ R) (app (node r y) t) := by
  generalize hh : idx r = a at h
  cases h with
  | root => simp [idx,natT] at hh
  | sky => exact (idx_ne r hh).elim
  | @nil s _ _ hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    exact plain_cons hg hr he ho
  | @ridgeCase s m _ _ _ hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    exact (read_face hg hx).cons hr he ho
  | @peak s m _ _ hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    exact (read_peak hg hx).cons hr he ho
  | @mark s m _ _ _ hb hn hg =>
    obtain rfl : r = s := Nat.succ.inj (Strip.mono.injective hh)
    by_cases hm : m.triples ≠ 0 ∨ m.pairs ≠ 0
    · exact (read_mark hg hb hn hx hm).cons hr he ho
    push Not at hm
    have hm' : m = start 0 := by cases m; simp [start] at *; exact hm
    subst m
    exact tag_cons (hb.fleet _) hb.ot hg hr hx he ho

theorem Raw.floor (h : Raw g d a L x) : Floor d L := by
  cases h with
  | nil h | sky h | root h => exact h.shape.lower
  | ridgeCase h => rw [face_train];exact train_floor h.shape _ _ _
  | @peak r m M _ h =>
    have hh : Floor d (train d (r+1) (inc m) [] ++ M) := train_floor h.shape _ _ _
    intro j;simpa [train,row] using hh (i := j)
  | mark _ _ h => exact train_floor h.shape _ _ _

theorem Raw.sky_read (hv : Raw g d wT M x) : Reading d M x := by
  generalize he : wT = a at hv
  cases hv with
  | root => contradiction
  | sky h => exact h
  | nil | ridgeCase | peak | mark => exact (idx_ne _ he.symm).elim


mutual
inductive Run (g : T) : T → Nat → Mat → T → T → Prop
  | nil {r d : Nat} : Run g (idx r) d [] z z
  | sky {d : Nat} : Run g wT d [] z z
  | ridgeCase {r d : Nat}{m : Count}{k : Nat} : Run g (idx r) d (face d r m k) (snow m k) (snow m k)
  | peak {r d : Nat}{m : Count} : Run g (idx r) d (chain d (r+1) (inc m)) (peak m (r+1)) (peak m (r+1))
  | mark {r d : Nat}{m : Count} {S : Cargo} : Packet m r S → allowed m S →
      (∀ m ∈ S, Body g wT 0 m.1 m.2) →
      Run g (idx r) d (train d (r+1) m S) (cost m S) (cost m S)
  | root {d : Nat} : isOT (psi z g z) = true → Run g z d [] g g
  | snoc {a x b w u v : T} {r d : Nat} {L R M : Mat} :
      Run g a d L x b → Run g (idx r) (d+1) R w u → Tree M v →
      isOT (app w v) = true → Edge a x b r (app u v) →
      Run g a d (L ++ (d,r+1,0)::(R ++ liftBy (d+1) M))
        (app x (node r (app u v))) (feed a b r (app u v))

inductive Body (g : T) : T → Nat → Mat → T → Prop
  | mk {a x b v : T} {d : Nat} {L N : Mat} (hr : Run g a d L x b)
      (ht : Tree N v) (ho : isOT (app x v) = true) :
      Body g a d (L ++ liftBy d N) (app b v)
end



structure Bundle (g : T) (m : Count)(r : Nat) (S : Cargo) : Prop extends Packet m r S where
  carry : ∀ m ∈ S, Body g wT 0 m.1 m.2

theorem Bundle.run (h : Bundle g m r S) (hn : allowed m S) {d : Nat} :
    Run g (idx r) d (train d (r+1) m S) (cost m S) (cost m S) := .mark h.toPacket hn h.carry

theorem Body.unpack (h : Body g a d M y) : ∃ L x b N v, M = L ++ liftBy d N ∧ y = app b v ∧
    Run g a d L x b ∧ Tree N v ∧ isOT (app x v) = true := by
  cases h with
  | mk hr ht ho => exact ⟨_,_,_,_,_,rfl,rfl,hr,ht,ho⟩

theorem Run.ot (h : Run g a d L x b) : isOT x = true := by
  cases h with
  | nil | sky => rfl
  | ridgeCase => exact snow_ot _ _
  | peak => exact peak_ot _ _
  | mark hh _ _ => exact hh.ot
  | root ho => exact isOT_arg ho
  | snoc _ _ _ _ he => exact he.raw

def Before (g a : T) (d : Nat) (L : Mat) (x : T) :=
  ∀ {M y}, Reading d M y → isOT (app x y) = true → Raw g d a (L++M) (app x y)

theorem Run.read (h : Run g a d L x b) : Before g a d L x ∧ spArg a z x = b := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | mk => trivial
  | sky => exact ⟨fun h _ => .sky h,rfl⟩
  | nil => exact ⟨fun h _ => .nil h,rfl⟩
  | @ridgeCase r d m k =>
    refine ⟨fun h _ => .ridgeCase h,?_⟩
    have he := sp_fold (snow m k) z (snow_node r m k)
    rw [sp_eq_spArg] at he;exact (psi.inj he).2.1
  | @peak r d m =>
    refine ⟨fun h _ => .peak h,?_⟩
    have he := sp_fold (Arch.peak m (r+1)) z (peak_node m r (r+1))
    rw [sp_eq_spArg] at he;exact (psi.inj he).2.1
  | @mark r d m S hb hn _ _ =>
    refine ⟨fun h _ => .mark hb hn h,?_⟩
    have he := sp_fold (cost m S) z (hb.node)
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
    have hu := ih'.1 (ground ht _) ho
    have he := normalize r ho
    have hh := sp_fold v u hf.child
    rw [sp_eq_spArg] at hh
    rw [spArg_app,ih'.2,(psi.inj hh).2.1] at he
    exact ih.1 (hu.cons hn ho he (isOT_app_right hv)) hv

theorem Run.body (h : Run g a d L x b) : Body g a d L b :=
  by simpa [lift_nil] using Body.mk h empty_tree (by simpa using h.ot : isOT (app x z) = true)

theorem Body.raw (h : Body g a d L b) (ho : isOT (psi a b z) = true) :
    ∃ x, Raw g d a L x ∧ isOT x = true ∧ spArg a z x = b := by
  obtain ⟨_,_,u,_,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  refine ⟨_,hr.read.1 (ground ht _) hv,hv,?_⟩
  have hh := sp_fold v u ho
  rw [sp_eq_spArg] at hh
  rw [spArg_app,hr.read.2,(psi.inj hh).2.1]

theorem Run.floor (h : Run g a d L x b) : Floor d L := by
  have hh := h.read.1 (ground empty_tree _) (by simpa using h.ot)
  rw [lift_nil,List.append_nil,app_z_right] at hh
  exact fun {_} hi => hh.floor hi


theorem Run.attach (h : Run g a d L x b) (h' : Run g (idx r) (d+1) R w u)
    (hf : Edge a x b r u) :
    Run g a d (L ++ (d,r+1,0)::R) (app x (node r u)) (feed a b r u) := by
  simpa [lift_nil] using h.snoc h' empty_tree (by simpa using h'.ot) (by simpa using hf :
    Edge a x b r (app u z))

theorem Run.join (hp : Run g a d L x b) (h : Body g (idx r) (d+1) M y) (hf : Edge a x b r y) :
    Run g a d (L ++ block r d M) (app x (node r y)) (feed a b r y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := h.unpack
  exact hp.snoc hr ht hv hf

def Rep (P : Mat) (g : T) (N : Mat) (t : T) : Prop :=
  ∃ M y, Body g z 1 M y ∧ N = P ++ M ∧ t = psi z y z

theorem Body.empty (h : Body g z d [] y) : y = g := by
  obtain ⟨_,_,_,_,v,he,rfl,hr,ht,_⟩ := h.unpack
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
    have hv := hr.simple.raw s.seed s.eq hm hs hx
    have ht : isOT (Snoc.arg (P++M)) = true := hv.symm ▸ hx
    refine ⟨ha,ht,?_⟩
    have hh := Snoc.root_formula ha hs.1 hs.2 ht
    rw [hv,he] at hh
    rw [← hh]
    exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hh];exact ho)

#print axioms Rep.data


theorem Bundle.raise (h : Bundle g m r S) (hs : r ≤ s) : Bundle g m s S := ⟨h.toPacket.raise hs,h.carry⟩

theorem Bundle.nil : Bundle g m r [] :=
  ⟨⟨by rw [cost_nil];exact mult_ot _,by simp [Fleet],by simp,by simp,.inr (by simp [Port.First])⟩,by simp⟩

theorem Bundle.left (h : Bundle g m r (S++U)) : Bundle g m r S := by
  have hh := h.ot
  rw [cost_app] at hh
  exact ⟨⟨isOT_app_left hh,fun d p hp => h.fleet d p (List.mem_append_left _ hp),
    fun p hp => h.small p (List.mem_append_left _ hp),fun p hp => h.closed p (List.mem_append_left _ hp),
    h.first.imp_right Port.First.left⟩,fun p hp => h.carry p (List.mem_append_left _ hp)⟩

theorem Bundle.mass (h : Bundle g m r S) (hn : S ≠ []) : Mass (cost m S) := by
  refine ⟨h.ot,?_,fun _ hq => cost_mem hq⟩
  apply le_trans _ (ge_right h.ot)
  cases S with
  | nil => contradiction
  | cons => exact (Mountain.upper_ge _).trans (le_app_self _ _)

theorem Run.move (h : Run g a d L x b) (e : Nat) : Run g a e (shift d e L) x b := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) generalizing e with
  | nil => exact .nil
  | sky => exact .sky
  | root ho => exact .root ho
  | @ridgeCase r d m k =>
    rw [face_train,train_shift,← face_train];exact .ridgeCase
  | peak => rw [chain_shift];exact .peak
  | mark h hn hc _ => rw [train_shift];exact .mark h hn hc
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih ih' =>
    have hs : shift d e (L ++ (d,r+1,0)::(R ++ liftBy (d+1) M)) =
        shift d e L ++ (e,r+1,0)::(shift (d+1) (e+1) R ++ liftBy (e+1) M) := by
      have hx := shift_next (e := e) hr.floor
      have hy := shift_next (e := e) (ground ht (d+1)).shape.lower
      rw [shift_ground] at hy
      simp only [shift,List.map_append,List.map_cons,Nat.sub_self,Nat.zero_add] at hx hy ⊢
      rw [hx,hy]
    rw [hs];exact (ih _).snoc (ih' _) ht ho hf

theorem Body.move (h : Body g a d M y) (e : Nat) : Body g a e (shift d e M) y := by
  cases h with
  | @mk _ _ _ _ _ L N hr ht ho =>
    rw [show shift d e (L ++ liftBy d N) = shift d e L ++ shift d e (liftBy d N) from
      List.map_append ..,shift_ground]
    exact .mk (hr.move _) ht ho

theorem Body.floor (h : Body g a d M y) : Floor d M := by
  cases h with
  | mk hr ht ho => exact fun hi => (hr.read.1 (ground ht _) ho).floor hi

theorem Body.lift (h : Body g a 0 M y) (d : Nat) : Body g a d (liftBy d M) y := by
  simpa only [shift_zero] using h.move d


theorem Body.sky_empty (h : Body g wT d M y) : M = [] ↔ y = z := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,_⟩ := h.unpack
  have hv : N = [] ↔ v = z := by
    constructor
    · intro he;rw [← ht.eval,he];rfl
    intro hz
    by_contra hn
    have hh := (ht.child hn 0).2
    rw [hz] at hh;exact not_lt_z _ hh
  have hn : liftBy d N = [] ↔ N = [] := by simp [← List.length_eq_zero_iff,Groups.lift_length]
  rw [List.append_eq_nil_iff,hn,hv]
  constructor
  · rintro ⟨hl,rfl⟩
    rw [app_z_right]
    cases hr with
    | sky => rfl
    | snoc => simp at hl
  intro he
  obtain ⟨hb,rfl⟩ := app_eq_z he
  refine ⟨?_,rfl⟩
  cases hr with
  | sky => rfl
  | snoc _ _ _ _ hf =>
    have h := step_append hf.child hf.ordered
      (a := wT) (fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim)
    rw [feed,h] at hb
    cases (app_eq_z hb).2

#print axioms Body.move
#print axioms Body.sky_empty
end Ytosk.Inverse.Arch

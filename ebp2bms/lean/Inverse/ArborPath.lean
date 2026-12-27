import Inverse.ArborBase

/-! # Nested columns with mixed initial segments -/
namespace Ytosk.Inverse.Arbor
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
    by_cases hm : m.blocks.1 ≠ [] ∨ m.pairs ≠ 0
    · exact (read_mark hg hb hn hx hm).cons hr he ho
    push Not at hm
    have hm' : m = start Canopy.empty := by
      obtain ⟨⟨S,h⟩,n⟩ := m
      change S = [] ∧ n = 0 at hm
      obtain ⟨rfl,rfl⟩ := hm
      rfl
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
    have he := sp_fold (Arbor.peak m (r+1)) z (peak_node m r (r+1))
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
end Ytosk.Inverse.Arbor

/-! # The last branch inside a mixed prefix -/
namespace Ytosk.Inverse.Arbor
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

open Deep (ground_small small_append)
open Nested (upper_mono)
theorem Run.safe (h : Run g a d L x b) (ha : a = wT) :
    x = b ∧ (b < bound m s → Safe m s b) := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => exact ⟨rfl,fun _ => by simp [Safe,comps]⟩
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht _ hf ih _ =>
    subst a
    obtain ⟨rfl,hx⟩ := ih rfl
    rw [sky_eq hf]
    refine ⟨rfl,fun hl => ?_⟩
    obtain ⟨h1,h2⟩ := pieces_lt hl hf.raw
    apply (hx h1).add _ hf.raw
    rcases (bound_le h2).eq_or_lt with rfl|he
    · exact safe_child ((psi_lt_psi_z_iff.mp h2).resolve_left (lt_irrefl _)).2 hf.child
    unfold Safe
    rw [comps_nil_of_lt_Om hf.child (psi_lt_om_iff.mpr (show idx r < idx s from Strip.mono (Nat.succ_lt_succ he)))]
    simp

theorem Run.small (h : Run g a d L x b) (ha : a = wT) (hb : b < bound m s) : Small d (s+2) L := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => intro j hj;contradiction
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih _ =>
    subst a
    obtain ⟨rfl,_⟩ := Run.safe (m := m) (s := s) (by assumption : Run g wT d L x b) rfl
    rw [sky_eq hf] at hb
    obtain ⟨h1,h2⟩ := pieces_lt hb hf.raw
    apply small_append (ih rfl h1)
    rintro (_|j) hj he
    · exact ⟨show r+1 < s+2 by have := bound_le h2;omega,rfl⟩
    change entry (R ++ liftBy (d+1) M) 0 j = d at he
    have hv := (hr.read.1 (ground ht _) ho).floor (Nat.lt_of_succ_lt_succ hj)
    rw [he] at hv;omega

theorem Body.read (h : Body g wT d M y) (hy : y < bound m s) : Reading d M y ∧ Small d (s+2) M ∧ Safe m s y := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe (m := m) (s := s) rfl
    have hl := (pieces_lt hy ho).1
    exact ⟨(hr.read.1 (ground ht _) ho).sky_read,small_append (hr.small rfl hl) (ground_small ht),
      (hx hl).add (.ground ht) ho⟩

theorem bundle (hc : ∀ p ∈ S, Body g wT 0 p.1 p.2)
    (hs : ∀ p ∈ S, p.2 < bound m r) (ho : isOT (cost m S) = true)
    (hf : m.pairs = 0 ∨ Port.First S) : Bundle g m r S :=
  ⟨⟨ho,fun d p hp => by
    have h := ((hc p hp).lift d).read (hs p hp)
    exact ⟨h.1,h.2.1⟩,hs,fun p hp => ((hc p hp).read (hs p hp)).2.2,hf⟩,hc⟩

theorem Bundle.more (h : Bundle g m r S) (ht : Body g wT 0 M x) (hl : x < bound m r)
    (ho : isOT (app (cost m S) (upper x)) = true) (hn : allowed m S ∨ x ≠ z) :
    Bundle g m r (S++[(M,x)]) := by
  refine bundle ?_ ?_ (by rw [cost_more];exact ho) ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.carry p hp
    rw [List.mem_singleton.mp hp];exact ht
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.small p hp
    rw [List.mem_singleton.mp hp];exact hl
  rcases h.first with hm|hf
  · exact .inl hm
  by_cases ha : m.pairs = 0
  · exact .inl ha
  right
  by_cases he : S = []
  · subst S
    rintro p S he;cases he
    exact fun hz => hn.elim (fun hh => (hh.resolve_left ha) rfl) (fun hh => hh (ht.sky_empty.mp hz))
  exact hf.extend he

theorem Bundle.attach (h : Bundle g m r S) (ht : Body g wT (d+1) M x)
    (hl : x < bound m r) (ho : isOT (app (cost m S) (upper x)) = true) (hn : allowed m S ∨ x ≠ z) :
    Run g (idx r) d (train d (r+1) m S ++ (d,r+2,1)::M)
      (app (cost m S) (upper x)) (app (cost m S) (upper x)) := by
  have hh := (h.more (ht.move 0) hl ho hn).run (d := d) (.inr (by simp))
  rw [train,Mountain.row_snoc,cost_more,box,shift_back ht.floor,← List.append_assoc] at hh
  exact hh

#print axioms Bundle.attach
open Mountain (Copies Above above_tag above_append printCol box_floor row_cons unitRow rises row_floor)
open Groups (lift_length)
variable {j p : Nat}

open Badge (Layout Floor)
open Deep (one_ancestor active_pos no_guard)
theorem copy_payload (he : N = A ++ liftBy (d+1) M ++ R)
    (hm : Body g wT 0 M x) (hx : x < bound m s) (hv : s+1 ≤ entry N 1 p)
    (hp : p < A.length) (j : Nat) :
    Copies N p A.length j (liftBy (d+1) M) (liftBy (d+1+j) M) := by
  refine ⟨by simp [lift_length],?_⟩
  intro k hk
  have hk' : k < M.length := by rwa [lift_length] at hk
  obtain ⟨ht,hs,_⟩ := (hm.lift (d+1)).read hx
  have hg := no_guard he ht.shape hs hp hv (i := A.length+k) (by omega) (by omega)
  have hc : col N (A.length+k) = col (liftBy (d+1) M) k := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hk,List.take_left]
  rw [printCol,if_neg hg,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  simp [lift_shift,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hk',Nat.add_assoc]

theorem copy_row (he : N = A ++ row (d+1) (s+1) S ++ R) (hcarr : ∀ u ∈ S, Body g wT 0 u.1 u.2) (hsmall : ∀ u ∈ S, u.2 < bound m s)
    (hc : col N p = (d,s+1,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (row (d+1) (s+1) S) (row (d+1+j) (s+1+j) S) := by
  induction S generalizing A with
  | nil => exact ⟨rfl,fun _ hh => by contradiction⟩
  | cons m S ih =>
    obtain ⟨M,x⟩ := m
    let B := box (d+1) (s+1) M
    have he' : N = A ++ B ++ (row (d+1) (s+1) S ++ R) := by simp [he,B,row_cons]
    have hh : col N A.length = (d+1,s+2,1) := by
      rw [he',List.append_assoc];exact Blocks.col_right A (B++(row (d+1) (s+1) S ++ R)) 0
    have hl : A.length < N.length := by rw [he'];simp [B,box]
    have hg : TRIO.le1 N p A.length :=
      ⟨hp.1.trans hl,hl,.single ((par1_iff N hl).mp (above_tag hp hc hh))⟩
    rw [row_cons,row_cons]
    apply Copies.join
    · have h1 : Copies N p A.length j [(d+1,s+2,1)] [(d+1+j,s+1+j+1,1)] := by
        apply Copies.single
        rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
      have h2 := copy_payload (M := M) (d := d+1) (A := A ++ [(d+1,s+2,1)])
        (R := row (d+1) (s+1) S ++ R) (N := N) (p := p) (by simp [he',B,box])
        (hcarr (M,x) List.mem_cons_self) (hsmall (M,x) List.mem_cons_self) (e1_of_col hc).symm.le (by have := hp.1;simp;omega) j
      rw [List.length_append,show d+1+1+j = d+1+j+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (fun _ hh => hcarr _ (List.mem_cons_of_mem _ hh)) (fun _ hh => hsmall _ (List.mem_cons_of_mem _ hh))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2

theorem expand_rises (A : Mat) (d n : Nat) (hs : Bundle g m s S) :
    expand (A ++ unit d (s+1) m S ++ [(d+1,s+2,1)]) n =
      A ++ rises d (s+1) m S n :=
  expand_with A d (s+1) m n (fun he => copy_row he hs.carry hs.small)

#print axioms expand_rises
end Ytosk.Inverse.Arbor

namespace Ytosk.Inverse.Arbor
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

open Normal (leaf_cof leaf_fs idx_succ)
open Deep (nat_lt spike_cof spike_fs)
open Nested (upper_mono)
open Mountain (shape_floor no_pile)
open Climb (spike)

theorem empty_tag (g : T) (d s : Nat) (m : Count) (hm : m.pairs = 0) :
    Run g (idx s) d (chain d (s+1) m ++ [(d,s+2,1)]) (carry m Lift.W) (carry m Lift.W) := by
  have ho : isOT (psi z (carry m Lift.W) z) = true := carry_root (by decide) (by decide) _
  have ht := (Bundle.nil (m := m) (r:=s)).attach (Run.sky (g:=g) (d:=d+1)).body (z_lt_psi _ _ _)
    (by rw [cost_nil];exact isOT_arg ho) (.inl (.inl hm))
  rw [cost_nil,train,show row d (s+1) [] = [] from rfl,List.append_nil] at ht
  exact ht

theorem suppressed (g : T) (d s : Nat)(m : Count) :
    Run g (idx s) d (chain d (s+1) (inc m) ++ [(d,s+2,1)])
      (amount (inc m)) (amount (inc m)) := by
  have hh := Run.ridgeCase (d := d) (r := s) (m := m) (k := 0) (g := g)
  rw [snow,show Mountain.bare 0 = [] from rfl,cost_nil] at hh
  exact hh

inductive Branch (g : T) : Nat → T → Nat → Mat → Nat → T → Prop
  | leaf {k : Nat} {a x b : T} {d : Nat} {L : Mat} :
      Run g a d L x b → Edge a x b k z →
      Branch g k a d L d (app b (node k z))
  | up {k : Nat} {a x b y : T} {d e r : Nat} {L R : Mat} :
      Run g a d L x b → Branch g k (idx r) (d+1) R e y → natT k < idx r → Edge a x b r y →
      Branch g k a d (L ++ (d,r+1,0)::R) e (feed a b r y)

  | peak {k s d : Nat}{m : Count} : k = s+1 →
      Branch g k (idx s) d (chain d (s+1) m ++ [(d,s+2,1)]) (d+1) (peak m (s+1))
  | tag {k s d e : Nat}{m : Count} {S : Cargo} {A : Mat} {y : T} :
      Bundle g m s S → Branch g k wT (d+1) A e y → k ≤ s → y < bound m s → isOT (app (cost m S) (upper y)) = true →
      Branch g k (idx s) d (train d (s+1) m S ++ (d,s+2,1)::A) e (app (cost m S) (upper y))

theorem Branch.full (h : Branch g k a d A e y) :
    ∃ x, Run g a d (A ++ [(e,k+1,0)]) x y := by
  induction h with
  | @peak s d m he =>
    subst k
    rw [List.append_assoc,← show Port.core d (s+1) = [(d,s+2,1)] ++ [(d+1,s+2,0)] from rfl,← chain_end]
    exact ⟨_,.peak⟩
  | leaf hp hf => rw [← hf.leaf]; exact ⟨_,hp.attach .nil hf⟩
  | up hp _ _ hf ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]; exact ⟨_,hp.attach h hf⟩
  | tag hs hh _ hy ho ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach h.body hy ho (.inr (by intro he;have := h.body.sky_empty.mpr he;simp at this))⟩

theorem Branch.data (h : Branch g k a d A e y) :
    isOT (psi a y z) = true ∧ cof y = .big (natT k) ∧ Tail (natT k) y := by
  induction h with
  | @peak s d m he =>
    subst k
    refine ⟨peak_node _ _ _,peak_cof m s,.inr ⟨wT,node (s+1) z,?_,by simp [node],
      not_succ_of_cof_big (leaf_cof _)⟩⟩
    rw [Arbor.peak,carry,last_app _ (by simp [prior,upper])];rfl
  | @leaf a x b d L _ hf =>
    refine ⟨hf.leaf ▸ hf.parent,?_,.inl ?_⟩
    · rw [cof_app _ (show node k z ≠ z by simp [node]),leaf_cof]
    rw [last_app _ (show node k z ≠ z by simp [node]),node,idx_succ];rfl
  | @up _ _ _ y _ _ _ _ _ _ _ hl hf ih =>
    obtain ⟨_,hc,ht⟩ := ih
    have hn := show y ≠ z from fun e => by rw [e] at hc; contradiction
    exact ⟨hf.parent,cof_step hf.child (cof_psi_pass hn hc hl),
      hf.tail ht hn (not_succ_of_cof_big hc)⟩

  | @tag s d e m S A y hs h hk hcap ho ih =>
    obtain ⟨ht,hc,_⟩ := ih
    obtain ⟨_,hr⟩ := h.full
    have hb := hs.more (hr.body.move 0) hcap ho (.inr (by intro he;rw [he] at hc;contradiction))
    have hh := hb.toPacket.node
    rw [cost_more] at hh
    have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
    refine ⟨hh,?_,.inr ⟨wT,y,?_,hn,not_succ_of_cof_big hc⟩⟩
    · rw [cof_app _ (by simp [upper])]
      exact cof_psi_pass hn hc (nat_lt k)
    rw [last_app _ (by simp [upper])];rfl

theorem Branch.drop (h : Branch g k a d A e y) (ha : isOT a = true) :
    ∃ x v, Run g a d A x v ∧ isOT (psi a v z) = true ∧ Close a y v ∧ v ≤ fs y one := by
  induction h with
  | @peak s d m he =>
    subst k
    by_cases hm : m.pairs = 0
    · refine ⟨_,_,empty_tag _ _ _ _ hm,to_node (carry_root (by decide) (by decide) _) s,?_,?_⟩
      · exact .inl ⟨lhd_app _ (lhd_psi _ (lhd_zero (by simp [node]))),amount m,wT,
          Om (idx (s+1)),Lift.W,rfl,rfl,.inr (.inl ⟨z,rfl⟩)⟩
      rw [peak_fs];exact app_le_app_left _ (show Lift.W ≤ upper one by decide)
    · obtain ⟨m,rfl⟩ := Arbor.split hm
      refine ⟨_,_,suppressed _ _ _ _,to_node (mult_root _) _,
        dropped s m _ (Ramp.prior_mass _) (peak_ot (inc m) (s+1)),?_⟩
      rw [peak_fs];exact le_app_self _ _
  | @leaf a x b d L hp hf =>
    have ho := hf.parent
    rw [hf.leaf] at ho
    have hn : node k z ≠ z := by simp [node]
    refine ⟨x,b,hp,ot_prefix ho,.inl ⟨?_,b,idx k,z,z,rfl,by simp,.inl rfl⟩,?_⟩
    · simpa using lhd_app b (lhd_zero (η := z) hn)
    rw [fs_app _ hn,leaf_fs]
    exact le_app_self _ _
  | @up a x b y d e r L R hp hr hl hf ih =>
    obtain ⟨w,v,hw,ho,hh,hv⟩ := ih (isOT_natT _)
    obtain ⟨hf',hh'⟩ := hf.close ha ho hh
    exact ⟨_,_,hp.attach hw hf',hf'.parent,hh',hf.bound hr.data.2.1 hl hr.data.2.2 ho hv⟩
  | @tag s d e m S A y hs h hk hcap ho ih =>
    obtain ⟨_,v,hv,ht,hc,hb⟩ := ih (by decide)
    have hl := hc.soft
    have hx : isOT (app (cost m S) (upper v)) = true := by
      apply isOT_app_of hs.ot ht
      intro q hq
      exact (upper_mono hl.1).le.trans (summand_ge_of_app ho hq)
    by_cases hn' : allowed m S ∨ v ≠ z
    case neg =>
      have hm := (not_or.mp hn').1
      have hz := not_not.mp (not_or.mp hn').2
      obtain ⟨hm0,hS⟩ := not_or.mp hm
      obtain rfl := not_not.mp hS
      obtain ⟨m,rfl⟩ := Arbor.split hm0
      have he := hv.body.sky_empty.mpr hz
      subst A
      rw [train,show row d (s+1) [] = [] from rfl,List.append_nil,cost_nil]
      rw [cost_nil] at ho
      refine ⟨_,_,suppressed _ _ _ _,to_node (mult_root _) _,
        dropped _ _ _ (mass_one (isOT_app_right ho)) ho,?_⟩
      rw [fs_app _ (by simp [upper])];exact le_app_self _ _
    have ho' := (hs.more (hv.body.move 0) (hl.1.trans hcap) hx hn').toPacket.node
    rw [cost_more] at ho'
    refine ⟨_,_,hs.attach hv.body (hl.1.trans hcap) hx hn',ho',.inl ⟨lhd_app _ (hl.psi _),
      _,_,_,_,rfl,rfl,.inr (.inl ⟨v,rfl⟩)⟩,?_⟩
    have hc := h.data.2.1
    have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,upper,fs_psi_pass hn hc (nat_lt k)]
    exact app_le_app_left _ (upper_mono.monotone hb)

/-- An entire copy beginning at the row-one parent. -/

def Piece (g : T) (k d : Nat) (M : Mat) (v : T) : Prop :=
  ∃ L x, M = (d,k+1,0)::L ∧ Run g (idx k) (d+1) L x v ∧ isOT (node k v) = true

theorem Piece.ot (h : Piece g k d M v) : isOT (node k v) = true := by
  obtain ⟨_,_,_,_,ho⟩ := h; exact ho

theorem Branch.fill (h : Branch g (k+1) a d A e y) (ha : idx k ≤ a) (hg : Piece g k e M v)
    (hp : isOT (psi a (fs y (node k v)) z) = true) :
    ∃ x, Run g a d (A ++ M) x (fs y (node k v)) := by
  have hv : Valid (node (k+1) z) (node k v) := by
    refine ⟨hg.ot,?_⟩
    rw [leaf_cof]; simpa only [node,← idx_succ] using Normal.leaf_lt k v
  induction h with
  | @peak s d m he =>
    obtain rfl := Nat.succ.inj he
    rw [peak_fs] at hp ⊢
    have hd := below_bound hp
    obtain ⟨R,w,rfl,hr,ht⟩ := hg
    have he : feed wT z k v = node k v :=
      step_append ht ht (fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim)
    have hf : Edge wT z z k v :=
      .inl ⟨fun _ h => ((idx_lt k).not_gt h).elim,.inl ⟨ht,by rw [he];exact isOT_app_right (isOT_arg hp),
        ht,ht,fun h => (h rfl).elim,fun _ _ _ h => (idx_ne _ h.symm).elim⟩⟩
    have hu := (Run.sky (d := d+1)).attach hr hf
    rw [he] at hu
    rw [List.append_assoc,List.singleton_append]
    have hh := (Bundle.nil (g := g) (r := k) (m := m)).attach hu.body hd
      (by rw [cost_nil];exact isOT_arg hp) (.inr (by simp [node]))
    rw [cost_nil,train,show row d (k+1) [] = [] from rfl,List.append_nil] at hh
    exact ⟨_,hh⟩
  | @tag s d e m S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (nat_lt _)] at hp ⊢
    have ht := isOT_app_right (isOT_arg hp)
    obtain ⟨_,hr⟩ := ih (idx_lt k).le hg ht
    have hh : Valid y (node k v) := by
      unfold Valid at hv ⊢;rw [hc];rw [leaf_cof] at hv;exact hv
    have hl := (fs_ot_lt (isOT_arg h.data.1) hh).2
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach hr.body (hl.trans hcap) (isOT_arg hp) (.inr (by
      intro he;have := hr.body.sky_empty.mpr he;obtain ⟨_,_,rfl,_⟩ := hg;simp at this))⟩
  | @leaf a x b d L h hf =>
    obtain ⟨R,w,rfl,hr,ho⟩ := hg
    rw [fs_app _ (by simp [node]),leaf_fs] at hp ⊢
    obtain ⟨hf',he⟩ := hf.insert ha ho hp
    rw [← he]; exact ⟨_,h.attach hr hf'⟩
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,ht⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hn := cof_psi_pass hy hc hl
    have hv' : Valid (node r y) (node k v) := by
      unfold Valid at hv ⊢
      rw [show cof (node r y) = _ from hn]; rw [leaf_cof] at hv; exact hv
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y (node k v) < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl ht (by simp [node] : node k v ≠ z)
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT (k+1)) from
      cof_step hf.child hn)] at he
    rw [he] at hp ⊢
    obtain ⟨_,hg'⟩ := ih (le_of_lt hl) hg ho
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,h.attach hg' (hf.replace ho hl' hp)⟩

theorem Branch.fill_zero (h : Branch g 0 a d A e y) (ht : Tree M v) (hn : v ≠ z)
    (hp : isOT (psi a (fs y v) z) = true) :
    Body g a d (A ++ liftBy e M) (fs y v) := by
  induction h with
  | @leaf a x b d L h hf =>
    rw [fs_app _ (by simp [node]),leaf_fs]
    refine .mk h ht (isOT_app_of h.ot ht.data.2.2.ot ?_)
    intro q hq
    exact (head_le_self _).trans ((val_lt_Om1 (Tower.val ht)).le.trans (summand_ge_of_app hf.raw hq))
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,hq⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hv' : Valid (node r y) v := by
      refine ⟨ht.data.2.2.ot,?_⟩
      rw [node,cof_psi_pass hy hc hl]; exact val_lt_Om1 (Tower.val ht)
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y v < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl hq hn
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT 0) from
      cof_step hf.child (cof_psi_pass hy hc hl))] at he
    rw [he] at hp ⊢
    rw [List.append_assoc,List.cons_append]
    exact (h.join (ih ho) (hf.replace ho hl' hp)).body

  | peak he => contradiction
  | @tag s d e m S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (by decide)] at hp ⊢
    have ht' := isOT_arg hp
    have hh := ih (isOT_app_right ht')
    rw [List.append_assoc,List.cons_append]
    have hl := (fs_ot_lt (isOT_arg h.data.1) (η := v)
      ⟨ht.data.2.2.ot,by rw [hc];exact val_lt_Om1 (Tower.val ht)⟩).2
    exact (hs.attach hh (hl.trans hcap) ht' (.inr (by
      intro he;have hj := hh.sky_empty.mpr he;have hx := congrArg List.length (List.append_eq_nil_iff.mp hj).2
      rw [Groups.lift_length,List.length_nil] at hx;apply hn;rw [← ht.eval,List.length_eq_zero_iff.mp hx];rfl))).body

#print axioms Branch.fill_zero
#print axioms Branch.drop
#print axioms Branch.fill
end Ytosk.Inverse.Arbor

namespace Ytosk.Inverse.Arbor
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
open Nested (upper_mono app_lt)
open Deep (nat_lt)

open Normal (index next_copy repetition diag_arg)

def trunk (s q d : Nat) (A : Mat) := (d,s+1,q)::A

theorem Run.lift (h : Run g a d L x b) (n : Nat) : Run g a (d+n) (liftBy n L) x b := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | mk => trivial
  | sky => rw [lift_nil];exact .sky
  | nil => rw [lift_nil]; exact .nil
  | @ridgeCase r d m k =>
    rw [face_train,train_lift,← face_train];exact .ridgeCase
  | peak => rw [chain_lift];exact .peak
  | mark h hn hc _ => rw [train_lift];exact .mark h hn hc
  | root ho => rw [lift_nil];exact .root ho
  | @snoc a x b w u v r d L R M _ _ ht ho hf ih ih' =>
    rw [show d+1+n = d+n+1 by omega] at ih'
    simpa [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using ih.snoc ih' ht ho hf

theorem Piece.lift (h : Piece g k d M v) (n : Nat) : Piece g k (d+n) (liftBy n M) v := by
  obtain ⟨L,x,rfl,hr,ho⟩ := h
  refine ⟨liftBy n L,x,by simp [lift_shift,TRIO.shiftr01],?_,ho⟩
  rw [show d+n+1 = d+1+n by omega]; exact hr.lift _

theorem Branch.depth (h : Branch g k a d A e y) : d ≤ e := by
  induction h with
  | peak => exact Nat.le_succ _
  | leaf => exact le_rfl
  | up _ _ _ _ ih | tag _ _ _ _ _ ih => exact Nat.le_of_succ_le ih

structure SeedPath (g : T) (k : Nat) (d e : Nat) (A : Mat) (y v : T) : Prop where
  branch : Branch g (k+1) (idx k) (d+1) A e y
  term : Piece g k d (block k d A) v
  drop : Soft v y
  bound : v ≤ fs y one

theorem Branch.start (h : Branch g (k+1) (idx k) (d+1) A e y) :
    ∃ v, SeedPath g k d e A y v := by
  obtain ⟨x,v,hr,ho,hh,hl⟩ := h.drop (isOT_natT _)
  exact ⟨v,h,⟨_,_,rfl,hr,ho⟩,hh.soft,hl⟩

namespace SeedPath
variable (h : SeedPath g k d e A y v)
include h

theorem seed (ha : a ≤ idx k) (ho : isOT (psi a y z) = true) :
    SeedOK a y (idx k) (node k v) :=
  h.drop.seed ho h.branch.data.2.1 ha h.term.ot h.bound

theorem iterate (n : Nat) :
    ∃ w, Piece g k d (repetition k d e A (n+1)) w ∧ gamS (idx k) y (node k v) n = node k w := by
  induction n with
  | zero =>
    have he : repetition k d e A 1 = block k d A := by
      rw [repetition,next_copy,show copies (block k d A) (e-d) 0 = [] from rfl,lift_nil,List.append_nil]
    exact ⟨v,he.symm ▸ h.term,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hh := hw.lift (e-d)
    rw [Nat.add_sub_of_le (Nat.le_of_succ_le h.branch.depth)] at hh
    have ho := h.branch.data.1
    have hc : cof y = .big (idx k) := h.branch.data.2.1
    have ht := isOT_diag_seed ho hc (lt_irrefl' _) (h.seed le_rfl ho) n
    rw [he] at ht
    obtain ⟨x,hx⟩ := h.branch.fill le_rfl hh ht
    refine ⟨fs y (node k w),⟨_,_,?_,hx,ht⟩,by rw [gamS,he];rfl⟩
    rw [repetition,next_copy]; rfl

end SeedPath
variable {j : Nat}
open Deep (parent_zero)

theorem Branch.climb_to {z₀ : Nat} (h : Branch g k a i A e y)
    (hi : i = d+1) (he : N.take (P ++ trunk s z₀ d A).length = P ++ trunk s z₀ d A)
    (hd : entry N 0 (P ++ trunk s z₀ d A).length = e)
    (hn : (P ++ trunk s z₀ d A).length < n)
    (hp : ∀ m > P.length, climb (par N 0) (fun j => decide (entry N 1 j < k+1))
        m (some P.length) = some q) :
    climb (par N 0) (fun j => decide (entry N 1 j < k+1))
      n (par N 0 (P ++ trunk s z₀ d A).length) = some q := by
  induction h generalizing P d s z₀ with
  | @peak r i m hh =>
    subst i k
    let B := P ++ trunk s z₀ d (chain (d+1) (r+1) m)
    have h0 : Floor (d+1) (chain (d+1) (r+1) m) := chain_floor _ _ _
    have h1 : Floor (d+2) [] := fun {_} h => by contradiction
    have hx : P ++ trunk s z₀ d (chain (d+1) (r+1) m ++ [(d+1,r+2,1)]) = B ++ [(d+1,r+2,1)] := by simp [trunk,B]
    rw [hx] at he hd hn ⊢
    have hh := parent_zero (A := B) (r := r+1) (z₀ := 1) h1 he hd
    have hy : entry N 0 B.length = d+1 := by
      rw [← entry_take _ _ (show B.length < (B ++ [(d+1,r+2,1)]).length by simp),he]
      exact e0_of_col (Blocks.col_right B [(d+1,r+2,1)] 0)
    have ht := (parent_zero (A := P) (r := s) (z₀ := z₀) h0 (front he) hy).1
    cases n with
    | zero => omega
    | succ n =>
      rw [hh.1,climb,if_neg (by rw [decide_eq_true_eq,hh.2];omega)]
      change climb _ _ n (par N 0 B.length) = _
      rw [show par N 0 B.length = some P.length from ht];exact hp _ (by simp [B,trunk] at hn;omega)
  | @leaf a x b i L hr hf =>
    subst i
    rw [trunk,(parent_zero hr.floor he hd).1]
    exact hp n (by simp [trunk] at hn;omega)
  | @up a x b y i e r L R hr h hl hf ih =>
    subst i
    have he' : P ++ trunk s z₀ d (L ++ (d+1,r+1,0)::R) =
        (P ++ trunk s z₀ d L) ++ trunk r 0 (d+1) R := by simp [trunk]
    rw [he'] at he hd hn ⊢
    apply ih rfl he hd hn
    intro m hm
    have hc : col N (P ++ trunk s z₀ d L).length = (d+1,r+1,0) := by
      rw [← col_take _ (by simp [trunk] :
        (P ++ trunk s z₀ d L).length < ((P ++ trunk s z₀ d L) ++ trunk r 0 (d+1) R).length),he]
      exact Blocks.col_right _ (trunk r 0 (d+1) R) 0
    have hh := (parent_zero hr.floor (front he) (e0_of_col hc)).1
    have hk : k < r+1 := by
      by_contra! he
      exact hl.not_ge (Strip.mono.monotone he)
    cases m with
    | zero => omega
    | succ m =>
      rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hc];omega),trunk,hh]
      exact hp _ (by simp [trunk] at hm;omega)

  | @tag r i e m S R y hs _ hk _ _ ih =>
    subst i
    let L := train (d+1) (r+1) m S
    have hL : Floor (d+1) L := by
      intro j
      have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
      simpa [L] using train_floor hh (r+1) m S (i := j)
    have he' : P ++ trunk s z₀ d (L ++ (d+1,r+2,1)::R) =
        (P ++ trunk s z₀ d L) ++ trunk (r+1) 1 (d+1) R := by simp [trunk]
    rw [he'] at he hd hn ⊢
    apply ih rfl he hd hn
    intro m hm
    have hc : col N (P ++ trunk s z₀ d L).length = (d+1,r+2,1) := by
      rw [← col_take _ (by simp [trunk] :
        (P ++ trunk s z₀ d L).length < ((P ++ trunk s z₀ d L) ++ trunk (r+1) 1 (d+1) R).length),he]
      exact Blocks.col_right _ (trunk (r+1) 1 (d+1) R) 0
    have hh := (parent_zero hL (front he) (e0_of_col hc)).1
    cases m with
    | zero => omega
    | succ m =>
      rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hc];omega),trunk,hh]
      exact hp _ (by simp [trunk] at hm;omega)

theorem Branch.level (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) : k ≤ s+1 := by
  by_contra! hl
  let N := P ++ block s d A ++ [(e,k+1,0)]
  have hn : standard N := by simpa [N,block] using hs
  have hi := (sInvX_std' hn.1).resolve_left hn.2
  have hc : col N (P ++ block s d A).length = (e,k+1,0) := Blocks.col_right _ [(e,k+1,0)] 0
  have hp : col N P.length = (d,s+1,0) := by
    rw [show N = P ++ (d,s+1,0)::(A ++ [(e,k+1,0)]) by simp [N,block]]
    exact Blocks.col_right _ ((d,s+1,0)::(A ++ [(e,k+1,0)])) 0
  have hh : par N 1 (P ++ block s d A).length = some P.length := by
    rw [par,e1_of_col hc]
    apply h.climb_to (N := N) (s := s) (z₀ := 0) rfl List.take_left (e0_of_col hc) (Nat.lt_succ_self _)
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hp];omega)]
  have := pred_level hi hh
  rw [e1_of_col hp,e1_of_col hc] at this;omega

theorem Branch.expand (h : Branch g (k+1) (idx k) (d+1) A e y) (P : Mat) (n : Nat) :
    Ytosk.expand (P ++ block k d (A ++ [(e,k+2,0)])) n =
      P ++ repetition k d e A n := by
  have he : block k d (A ++ [(e,k+2,0)]) = block k d A ++ [(e,k+2,0)] := rfl
  rw [he,← List.append_assoc]
  apply Badge.expand_copy (k := d) (r := k) ⟨by simp [block],rfl⟩
  let N := P ++ block k d A ++ [(e,k+2,0)]
  have hc : col N (P ++ block k d A).length = (e,k+2,0) := Blocks.col_right _ [(e,k+2,0)] 0
  have hp : col N P.length = (d,k+1,0) := by
    rw [show N = P ++ (d,k+1,0)::(A ++ [(e,k+2,0)]) by simp [N,block]]
    exact Blocks.col_right _ ((d,k+1,0)::(A ++ [(e,k+2,0)])) 0
  change par N 1 _ = _
  rw [par,e1_of_col hc]
  apply h.climb_to (N := N) (s := k) (z₀ := 0) rfl List.take_left (e0_of_col hc) (Nat.lt_succ_self _)
  intro m hm
  cases m with
  | zero => omega
  | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hp];omega)]

def Active (g : T) (r d : Nat) (M : Mat) (y : T) : Prop :=
  Piece g r d M y ∧ ∃ k i e A t v u, SeedPath g k i e A t v ∧
    u ≤ idx k ∧ DiagAt u t (idx k) (node r y) ∧ Tail (idx k) y ∧
    ∀ n, ∃ j ≥ n+1, ∃ R, Piece g r d R (fsD y (index k t v j)) ∧
      ∀ P, expand (P ++ M) (n+3) = P ++ R

theorem Branch.active (h : Branch g (k+1) (idx k) (d+1) A e y) :
    Active g k d (block k d (A ++ [(e,k+2,0)])) y := by
  obtain ⟨v,hv⟩ := h.start
  obtain ⟨x,hx⟩ := h.full
  obtain ⟨ho,hc,ht⟩ := h.data
  have hn : y ≠ z := by intro e; rw [e] at hc; contradiction
  refine ⟨⟨_,_,rfl,hx,ho⟩,k,d,e,A,y,v,idx k,hv,le_rfl,.here hn hc (lt_irrefl' _),ht,?_⟩
  intro n
  obtain ⟨w,hw,he⟩ := hv.iterate (n+2)
  rw [gamS] at he
  refine ⟨n+1,le_rfl,_,?_,fun P => h.expand P (n+3)⟩
  rw [fsD_eq_fs hc,index,(psi.inj he).2.1]
  exact hw

theorem Piece.up (hp : Run g (idx s) (d+1) L x b) (h : Piece g r (d+1) M y)
    (hf : Edge (idx s) x b r y) :
    Piece g s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨Q,w,rfl,hr,_⟩ := h
  exact ⟨_,_,rfl,hp.attach hr hf,hf.parent⟩

theorem Active.up (hp : Run g (idx s) (d+1) L x b) (h : Active g r (d+1) M y)
    (hf : Edge (idx s) x b r y) :
    Active g s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  obtain ⟨u',hl',hd'⟩ := hf.next_diag hd hl hy hns
  refine ⟨hg.up hp hf,k,i,e,A,t,v,u',hs,hl',hd',hf.tail ht hy hns,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs.seed hu ho) hd hl ht j (by omega)
  refine ⟨l,hj.trans hjl,block s d (L++R),?_,?_⟩
  · rw [hh]; exact hr.up hp hf'
  intro P
  simpa [block,List.append_assoc] using he (P ++ block s d L)

theorem Active.bounds (h : Active g r d M y) :
    cof (node r y) = .omega ∧ ∀ n, ∃ R w, Piece g r d R w ∧
    (∀ P, expand (P ++ M) (n+3) = P ++ R) ∧
    fs (node r y) (natT n) ≤ node r w ∧ node r w < node r y := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  refine ⟨hd.cof_omega,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  refine ⟨R,_,hr,he,?_⟩
  have hlo := hd.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) (Nat.le_of_succ_le hj))
  have hhi := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem Run.atomic (h : Run g z 1 L x b) (ha : Atomic P) : Atomic (P++L) := by
  have hh := h.read.1 (ground empty_tree _) (by simpa using h.ot)
  rw [lift_nil,List.append_nil] at hh
  generalize app x z = u at hh
  cases hh with
  | root hr => exact hr.shape.atomic ha

theorem Branch.root_level (h : Branch g k z 1 A e y) (ha : Atomic P)
    (hs : standard (P ++ A ++ [(e,k+1,0)])) : k = 0 ∧ par (P ++ A ++ [(e,k+1,0)]) 1 (P++A).length = some 0 := by
  let N := P ++ A ++ [(e,k+1,0)]
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N (P++A).length = (e,k+1,0) := Blocks.col_right _ [(e,k+1,0)] 0
  have hp : par N 1 (P++A).length = some 0 := by
    rw [par,e1_of_col hc]
    have hx : N.take (P++A).length = P++A := List.take_left
    generalize hh : (P++A).length+1 = n
    have hn : (P++A).length < n := by omega
    clear hh
    have he := e0_of_col hc
    clear hc
    generalize hN : N = M at *
    clear hN hs
    cases h with
    | leaf hr _ =>
      rw [(Seat.start hi (hr.atomic ha) hx).parent he]
      cases n with
      | zero => omega
      | succ n => rw [climb,if_pos (by rw [decide_eq_true_eq,hi.r01 _ hi.e00];omega)]
    | @up _ x b y _ e r L R hr hb hl hf =>
      rw [← List.append_assoc] at hx he hn ⊢
      apply hb.climb_to (P := P++L) (s := r) (z₀ := 0) rfl hx he hn
      intro m hm
      have hh : col M (P++L).length = (1,r+1,0) := by
        rw [← col_take _ (by simp : (P++L).length < (P++L++(1,r+1,0)::R).length),hx]
        exact Blocks.col_right _ ((1,r+1,0)::R) 0
      have hh' := Seat.start hi (hr.atomic ha) (front hx)
      have hk : k < r+1 := by
        by_contra! he
        exact hl.not_ge (Strip.mono.monotone he)
      have := hh'.prev
      cases m with
      | zero => omega
      | succ m =>
        rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hh];omega),hh'.parent (e0_of_col hh)]
        cases m with
        | zero => omega
        | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,hi.r01 _ hi.e00];omega)]
  refine ⟨?_,hp⟩
  have hh := pred_level hi hp
  change entry N 1 _ = entry N 1 _ + 1 at hh
  rw [hi.r01 _ hi.e00,e1_of_col hc] at hh;omega

theorem Piece.tag (hs : Bundle g m s S) (hp : Run g wT (d+2) L x b) (h : Piece g r (d+2) M y)
    (hf : Edge wT x b r y) (hlow : feed wT b r y < bound m s) (ho : isOT (app (cost m S) (upper (feed wT b r y))) = true) :
    Piece g s d (block s d (train (d+1) (s+1) m S ++ (d+1,s+2,1)::(L++M)))
      (app (cost m S) (upper (feed wT b r y))) := by
  obtain ⟨Q,w,rfl,hr,_⟩ := h
  have ht := (hp.attach hr hf).body
  have hn : feed wT b r y ≠ z := by intro he;have := ht.sky_empty.mpr he;simp at this
  have he := (hs.more (ht.move 0) hlow ho (.inr hn)).toPacket.node
  rw [cost_more] at he
  exact ⟨_,_,rfl,hs.attach ht hlow ho (.inr hn),he⟩

theorem Active.tag (hs : Bundle g m s S) (hp : Run g wT (d+2) L x b) (h : Active g r (d+2) M y)
    (hf : Edge wT x b r y) (hlow : feed wT b r y < bound m s) (ho : isOT (app (cost m S) (upper (feed wT b r y))) = true) :
    Active g s d (block s d (train (d+1) (s+1) m S ++ (d+1,s+2,1)::(L++M)))
      (app (cost m S) (upper (feed wT b r y))) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs',hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  obtain ⟨u',hl',hd'⟩ := hf.next_diag hd hl hy hns
  have hm := hg.tag (s := s) hs hp hf hlow ho
  let X := feed wT b r y
  have hx : X ≠ z ∧ isSucc X = false := by
    have he : X = app b (node r y) :=
      step_append hf.child hf.ordered
        (fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim)
    rw [he,isSucc_app _ (by simp [node])]
    exact ⟨fun e => (show node r y ≠ z by simp [node]) (app_eq_z e).2,hd.not_succ⟩
  have hn : upper X ≠ z := by simp [upper]
  have ha : DiagAt u' t (idx k) (app (cost m S) (upper X)) := DiagAt.append _ hn hd'
  have hb : DiagAt u' t (idx k) (node s (app (cost m S) (upper X))) :=
    .arg (fun h => hn (app_eq_z h).2) ha.not_succ ha
  refine ⟨hm,k,i,e,A,t,v,u',hs',hl',hb,
    .inr ⟨wT,X,by rw [last_app _ hn];rfl,hx.1,hx.2⟩,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs'.seed hu ho) hd hl ht j (by omega)
  have ht' := (fsD_seed (hs'.seed hl' (ha.ot_node ho)) ha ho l).1
  have he' : fsD (app (cost m S) (upper X)) (index k t v l) =
      app (cost m S) (upper (feed wT b r (fsD y (index k t v j)))) := by
    rw [fsD_app _ hn,upper,fsD_psi hx.1 hx.2,show X = _ from rfl,hh];rfl
  change isOT (fsD (app (cost m S) (upper X)) (index k t v l)) = true at ht'
  rw [he'] at ht'
  refine ⟨l,hj.trans hjl,block s d (train (d+1) (s+1) m S ++ (d+1,s+2,1)::(L++R)),?_,?_⟩
  · rw [he']
    apply hr.tag hs hp hf' _ ht'
    rw [← hh]
    have ht := (fsD_seed (hs'.seed hl' (hd'.ot_node hf.parent)) hd' hf.parent l).2.1
    rw [fsD_psi hx.1 hx.2] at ht
    exact ((psi_lt_psi_z_iff.mp ht).resolve_left (lt_irrefl _)).2.trans hlow
  intro P
  simpa [block,List.append_assoc] using he
    (P ++ block s d (train (d+1) (s+1) m S ++ (d+1,s+2,1)::L))

#print axioms Active.up
#print axioms Active.tag
#print axioms Branch.root_level
end Ytosk.Inverse.Arbor

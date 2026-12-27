import Inverse.InlayCut

/-! # Reading nested index-one nodes at arbitrary depth -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front)
open Inlay.Sub.Front (Supports)
variable {d : Nat} {M L P : Mat} {x y b : T}

/-- A forest that can be followed by any readable suffix of the same depth. -/
structure Prefix (d : Nat) (L : Mat) (x : T) : Prop where
  floor : Badge.Floor d L
  read : ∀ {M : Mat} {y : T}, Deep.Reading d M y → isOT (app x y) = true →
    Deep.Reading d (L ++ M) (app x y)

theorem Prefix.empty (d : Nat) : Prefix d [] z := ⟨by intro i hi;contradiction,fun h _ => h⟩

theorem node_floor (h : Badge.Floor (d+1) L) (r : Nat) :
    Badge.Floor d ((d,r+1,0)::L) := by
  rintro (_|i) hi
  · exact le_rfl
  exact (Nat.le_succ _).trans (h (Nat.lt_of_succ_lt_succ hi))

theorem Prefix.join (h : Prefix d L x) (g : Prefix d M y) :
    Prefix d (L++M) (app x y) := by
  refine ⟨fun hi => Canopy.floor_app h.floor g.floor hi,?_⟩
  intro N u hn ho
  rw [app_assoc] at ho ⊢
  rw [List.append_assoc]
  exact h.read (g.read hn (isOT_app_right ho)) ho

/-- The part of a matrix between the initial front and a position of depth d. -/
structure Scope (d : Nat) where
  f : Front
  left : Mat
  F : T → T
  loc : ∀ {P : Mat}, Atomic P → Badge.Located (P ++ (f.fixed ++ left)) d
  read : ∀ {M : Mat} {x : T}, Deep.Reading d M x → isOT (F x) = true →
    Deep.Reading 2 (left ++ M) (F x)
  inner : ∀ {x : T}, isOT (F x) = true → isOT x = true
  pos : ∀ {x : T}, x ≠ z → F x ≠ z
  omega : ∀ {x : T}, x ≠ z → cof x = .omega → ∀ n,
    cof (F x) = .omega ∧ fs (F x) (natT n) = F (fs x (natT n))
  big : ∀ {x : T}, x ≠ z → cof x = .big z → ∀ u,
    cof (F x) = .big z ∧ fs (F x) u = F (fs x u)

namespace Scope
variable (c : Scope d)
def part (M : Mat) := c.f.fixed ++ (c.left ++ M)
def arg (b x : T) := c.f.arg b (c.F x)
def val (b x : T) := c.f.val b (c.F x)
def win (M : Mat) (x : T) := Supports (c.part M) (c.f.term (c.F x))

theorem lim (b : T) (hn : x ≠ z) (hc : cof x = .omega) (n : Nat) :
    cof (c.val b x) = .omega ∧ fs (c.val b x) (natT n) = c.val b (fs x (natT n)) := by
  have hh := c.f.val_lim b (c.pos hn) (c.omega hn hc n).1 n
  rw [(c.omega hn hc n).2] at hh
  exact hh

theorem data (s : After.Base P b) (h : Prefix d M x)
    (hs : standard (P ++ c.part M)) (ho : isOT (c.val b x) = true) :
    Atomic (P ++ c.part M) ∧ Snoc.arg (P ++ c.part M) = c.arg b x ∧
    Roots (P ++ c.part M) (c.val b x) := by
  have hx := isOT_app_right (isOT_arg ho)
  have hy := isOT_app_right (isOT_arg hx)
  have hh := h.read (March.empty d) (by rw [app_z_right];exact c.inner hy)
  rw [List.append_nil,app_z_right] at hh
  have hr := c.f.reading (c.read hh hy) hx
  exact ⟨hr.shape.atomic s.seed.atomic,hr.roots s.seed s.eq (by simp) hs ho⟩

theorem seed (s : After.Base P b) (h : Prefix d M x) (ht : Tree (P ++ c.part M) (c.val b x)) :
    After.Base (P ++ c.part M) (c.arg b x) := by
  have ho := ht.data.2.2.ot
  obtain ⟨ha,he,_⟩ := c.data s h ⟨ht.data.1,ht.data.2.1⟩ ho
  refine ⟨⟨ha,ht,by rw [he];exact isOT_arg ho,?_⟩,he⟩
  rw [he,arg,Front.arg,summands_app]
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact s.seed.large _ hq
  rw [List.mem_singleton.mp hq];exact Low.part_le _

def root (f : Front) : Scope 2 where
  f := f
  left := []
  F := id
  loc := by
    intro P ha N hi he
    rw [List.append_nil] at he ⊢
    exact f.located ha hi he
  read := by intro M x h _;exact h
  inner := id
  pos := id
  omega := fun _ hc _ => ⟨hc,rfl⟩
  big := fun _ hc _ => ⟨hc,rfl⟩

def child {L : Mat} {x : T} (h : Prefix (d+1) L x) : Scope (d+1) where
  f := c.f
  left := c.left ++ (d,1,0)::L
  F := fun y => c.F (Low.part (app x y))
  loc := by
    intro P ha N hi he
    rw [← List.append_assoc c.f.fixed,← List.append_assoc P] at he ⊢
    exact Badge.Located.child (A:=P++(c.f.fixed++c.left)) (d:=d) (r:=0) (L:=L)
      (c.loc ha) h.floor hi he
  read := by
    intro M y hm ho
    have hy := c.inner ho
    have hh := Deep.plain_cons (h.read hm (isOT_arg hy)) (March.empty d) (r:=0)
      (c:=app x y) (sf_ot hy) (by rw [app_z_right];exact hy)
    rw [List.append_nil,app_z_right] at hh
    rw [List.append_assoc]
    exact c.read hh ho
  inner := fun ho => isOT_app_right (isOT_arg (c.inner ho))
  pos := fun _ => c.pos (by simp [Low.part])
  omega := by
    intro y hn hc n
    have hco : cof (app x y) = .omega := by rw [cof_app _ hn,hc]
    have hs := Normal.omega_psi one hco n
    rw [fs_app _ hn] at hs
    have hh := c.omega (by simp) hs.1 n
    rw [hs.2] at hh
    exact hh
  big := by
    intro y hn hc u
    have hne : app x y ≠ z := fun e => hn (app_eq_z e).2
    have hco : cof (app x y) = .big z := by rw [cof_app _ hn,hc]
    have hb : cof (Low.part (app x y)) = .big z := by
      rw [Low.part,cof,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco];rfl
    have hh := c.big (by simp [Low.part]) hb u
    have hf : fs (Low.part (app x y)) u = Low.part (app x (fs y u)) := by
      rw [Low.part,fs,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco]
      simp only [show lt z one = true from rfl,if_true]
      rw [fs_app _ hn];rfl
    rw [hf] at hh
    exact hh

theorem child_win (h : Prefix (d+1) L x) :
    (c.child h).win M y ↔ c.win ((d,1,0)::(L++M)) (Low.part (app x y)) := by
  simp [child,win,part,List.append_assoc]

end Scope

/-- At a fixed depth we can fill the next slot with any certified countable
matrix, or extend all prefixes at that depth by a common certified forest. -/
structure Stage (d : Nat) where
  mem : Scope d → Prop
  fill : ∀ {c : Scope d}, mem c → ∀ {M : Mat} {x : T}, Tree M x → c.win (liftBy d M) x
  grow : ∀ {L : Mat} {x : T}, Prefix d L x → (∀ c, mem c → c.win L x) →
    ∀ c, mem c → ∃ g, mem g ∧ ∀ {M : Mat} {y : T}, g.win M y → c.win (L++M) (app x y)

def first : Stage 2 where
  mem c := ∃ f, c = Scope.root f
  fill := by
    rintro _ ⟨f,rfl⟩ M x ht P b s hb hs ho
    exact f.close (D:=⟨_,hs⟩) s hb ht rfl ho
  grow := by
    rintro L x h hw _ ⟨f,rfl⟩
    let g : Front := {
      tailM := f.tailM ++ L
      stop := app f.stop x
      floor := fun hi => Canopy.floor_app f.floor h.floor hi
      reading := by
        intro M y hm ho
        rw [app_assoc] at ho ⊢
        rw [List.append_assoc]
        exact f.reading (h.read hm (isOT_app_right (isOT_arg ho))) ho
      base := by
        intro P b s hb hs ho
        exact hw _ ⟨f,rfl⟩ s hb hs ho }
    refine ⟨Scope.root g,⟨g,rfl⟩,?_⟩
    intro M y hg
    simp only [Scope.win,Scope.root,Scope.part,Front.fixed,Front.term,g,List.nil_append,List.cons_append,id_eq,
      List.append_assoc,app_assoc] at hg ⊢
    exact fun {_ _} s hb hs ho => hg s hb hs ho

#print axioms first
end Ytosk.Inverse.Spire

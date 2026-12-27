import Inverse.InlayRun

/-! # The limit of 210 followed by n copies of 310 -/
namespace Ytosk.Inverse.Inlay.Sub.Front
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Normal (many)
variable {P : Mat} {b : T} (f : Front)

def tip := Low.part (psi one one z)
def endM (P : Mat) := f.limit P ++ [(3,1,0),(4,0,0)]
def top (b : T) := f.val b tip

theorem expand_end (P : Mat) (n : Nat) :
    expand (f.endM P) n = P ++ (f.fixed ++ (2,1,0)::(row n).left) := by
  rw [row_matrix]
  simpa [endM,limit,cap,many,List.append_assoc] using
    Badge.repeat_at (L:=[]) (d:=3) (r:=0) (f.limit P) (by intro i hi;contradiction) n

theorem seq_end (b : T) (n : Nat) : cof (f.top b) = .omega ∧
    fs (f.top b) (natT n) = f.val b (Low.part (row n).value) := by
  have hh := f.val_lim b (x:=tip) (by decide) (by decide) n
  have he : fs tip (natT n) = Low.part (mulT (Om one) n) := by
    have hx := (Normal.omega_psi one (show cof (psi one one z) = .omega by decide) n).2
    rw [show fs (psi one one z) (natT n) = mulT (Om one) n from fs_succ_arg one z n] at hx
    exact hx
  rw [top,hh.2,he,row_arg]
  exact ⟨hh.1,rfl⟩

theorem tip_read : Deep.Reading 2 [(2,1,0),(3,1,0),(4,0,0)] tip := by
  have h : Deep.Reading 3 [(3,1,0),(4,0,0)] (psi one one z) :=
    Deep.plain_cons (Deep.ground Canopy.single 4) (March.empty 3) (r:=0) (c:=one)
      (by decide) (by decide)
  exact Deep.plain_cons h (March.empty 2) (r:=0) (c:=psi one one z) (by decide) (by decide)

theorem end_shape (P : Mat) :
    f.endM P = P ++ (f.fixed ++ [(2,1,0),(3,1,0),(4,0,0)]) := by
  simp [endM,limit,cap,List.append_assoc]

variable (s : After.Base P b) (hb : Inlay.arg ≤ b) (hs : standard (f.endM P))
  (ho : isOT (f.top b) = true)

include s hb hs ho in
theorem all_rows (n : Nat) :
    After.Closed P (expand (f.endM P) n) (f.arg b (Low.part (row n).value)) := by
  have ht : standard (expand (f.endM P) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have hv := (fs_ot_lt ho ⟨isOT_natT n,by rw [(f.seq_end b n).1]; exact ⟨_,rfl⟩⟩).1
  rw [(f.seq_end b n).2] at hv
  rw [expand_end] at ht ⊢
  exact (row n).base f s hb ht hv

include s hb hs ho in
theorem end_closed : After.Closed P (f.endM P) (f.arg b tip) := by
  have hr := f.reading tip_read (isOT_app_right (isOT_arg ho))
  have ha : Atomic (f.endM P) := by rw [end_shape]; exact hr.shape.atomic s.seed.atomic
  have hd : Snoc.arg (f.endM P) = f.arg b tip ∧ Roots (f.endM P) (f.top b) := by
    rw [end_shape] at hs ⊢
    exact hr.roots s.seed s.eq (by simp) hs ho
  have ht : Tree (f.endM P) (f.top b) := by
    apply Woods.by_fs hs hd.2 (f.seq_end b 0).1
    intro n
    rw [(f.seq_end b n).2]
    exact (f.all_rows s hb hs ho n).seed.tree
  have hv : Graft.Seed (f.endM P) (f.arg b tip) := by
    refine ⟨ha,ht,by rw [hd.1];exact isOT_arg ho,?_⟩
    rw [hd.1,arg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact s.seed.large _ hq
    rw [List.mem_singleton.mp hq]; exact Low.part_le _
  exact ⟨⟨hv,hd.1⟩,Low.Range.step hs ha.1 (Low.Range.seed hv)
    fun n => (f.all_rows s hb hs ho n).range⟩

#print axioms all_rows
#print axioms end_closed
end Ytosk.Inverse.Inlay.Sub.Front

namespace Ytosk.Inverse.Inlay
open T Forest
open Stack (Tree)
open Sub (initial)
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def summit : trio.State := ⟨initial.endM Canopy.roof.1,Locate.accepts_iff.mp (by decide)⟩
def ceiling := initial.top arg

theorem full : After.Closed Canopy.roof.1 summit.1 (initial.arg arg Sub.Front.tip) :=
  initial.end_closed Canopy.large.toBase le_rfl summit.2 (by decide)

theorem summit_tree : Tree summit.1 ceiling := full.seed.tree

theorem full_range : Low.Range Witness.highM.1 summit.1 :=
  Canopy.full_range.trans full.range

#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Inlay

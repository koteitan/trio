import Inverse.After

/-! # The limit with argument W_3 + W_1 -/
namespace Ytosk.Inverse.After
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
variable {P M : Mat} {b : T}

def limit (P : Mat) := Levels.limit P ++ [(2,1,0)]
def ceiling (b : T) := val b (Om one)
def tower (b : T) (n : Nat) := (val b)^[n] z

theorem matrix (P : Mat) :
    ∃ F, Hole P z (Levels.limit P) 2 F := by
  have hh := (Hole.root (P := P) (b := z) Full.nil).child (r := 0) tail_full
  simpa [Levels.limit,Woods.limit,diag,tailM,List.append_assoc] using
    (show ∃ F, Hole P z ((P ++ []) ++ (1,1,0)::tailM) 2 F from ⟨_,hh⟩)

theorem formula (b : T) : ∃ M, Hole [] b M 2 (val b) := by
  have h : Levels.Full 2 [(2,3,0)] W3 := .snoc (r := 2) (L := []) .nil (Word.nil _)
  exact ⟨_,(Hole.root (P := []) (b := b) Full.nil).child (r := 0) h⟩

theorem limit_cof (b : T) : cof (ceiling b) = .omega := by
  obtain ⟨_,h⟩ := formula b; exact (h.diagonal 0).1

theorem limit_fs (b : T) (n : Nat) : fs (ceiling b) (natT n) = tower b (n+1) := by
  obtain ⟨_,h⟩ := formula b; exact (h.diagonal n).2

theorem successor (b : T) (n : Nat) : tower b (n+1) = val b (tower b n) :=
  Function.iterate_succ_apply' ..

theorem shape (P : Mat) : limit P = P ++ (1,1,0)::(tailM ++ [(2,1,0)]) := by
  simp [limit,Levels.limit,Woods.limit,diag,tailM,List.append_assoc]

theorem top_word : Levels.Word 2 [(2,1,0)] (Om one) := (Word.nil 3).single 0

variable (s : Base P b) (hs : standard (limit P)) (ho : isOT (ceiling b) = true)

include s hs in
theorem zero : expand (limit P) 0 = [] := by
  obtain ⟨F,h⟩ := matrix P
  exact h.expand_cap s.seed.atomic hs 0

include s hs in
theorem step (n : Nat) : expand (limit P) (n+1) = put P (expand (limit P) n) := by
  obtain ⟨F,h⟩ := matrix P
  rw [form]
  exact h.cap_step s.seed.atomic hs n

include s hs ho in
theorem top_data : Snoc.arg (limit P) = arg b (Om one) ∧ Roots (limit P) (ceiling b) := by
  rw [shape] at hs ⊢
  exact data s.seed s.eq top_word (by decide) le_rfl hs ho

include s hs ho in
theorem children (n : Nat) :
    Tree (expand (limit P) n) (tower b n) ∧ Low.Range P (expand (limit P) n) := by
  induction n with
  | zero =>
    rw [zero s hs]
    exact ⟨Tree.two (Interval.high_step 0),fun D hc _ hd =>
      (hd (TRIO.seqlex_nil_iff.mpr hc.1.1)).elim⟩
  | succ n ih =>
    have he := step s hs n
    have ht : standard (expand (limit P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    have hv := (fs_ot_lt ho ⟨isOT_natT n,by rw [limit_cof]; exact ⟨_,rfl⟩⟩).1
    rw [limit_fs,successor] at hv
    have hh := close (D := ⟨_,ht⟩) s ih.1 he hv
    rw [he,successor]; exact ⟨hh.seed.tree,hh.range⟩

include s hs ho in
theorem tree : Tree (limit P) (ceiling b) := by
  refine .node (tower b) hs.1 hs.2 (top_data s hs ho).2 (fun n _ => (children s hs ho n).1) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← limit_fs]
      exact (fs_ot_lt ho ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hl
  obtain ⟨n,he⟩ := fs_cof_omega _ ho (limit_cof b) _ hy hl
  rw [limit_fs] at he
  exact ⟨n+1,he.le⟩

include s hs ho in
theorem full : Closed P (limit P) (arg b (Om one)) := by
  have ht := tree s hs ho
  have he := (top_data s hs ho).1
  have ha : Atomic (limit P) := by
    rw [shape]; exact ((tail_full.join top_word).single 0).atomic s.seed.atomic
  have hv : Graft.Seed (limit P) (arg b (Om one)) := by
    refine ⟨ha,ht,by rw [he]; exact isOT_arg ho,?_⟩
    rw [he,arg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact s.seed.large _ hq
    rw [List.mem_singleton.mp hq]; exact Low.part_le _
  exact ⟨⟨hv,he⟩,Low.Range.step hs ha.1 (Low.Range.seed hv) fun n => (children s hs ho n).2⟩

#print axioms full
end Ytosk.Inverse.After

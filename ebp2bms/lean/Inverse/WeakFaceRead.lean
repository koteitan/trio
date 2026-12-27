import Inverse.WeakFace

/-! # Reading below a block, including arbitrary shifted forests -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}



open Upper (Bound)
open Googology.Notation.ExBuchholz

open Groups (slice slice_length slice_shift liftBy)

namespace Face
open Low (Large val part_le val_lt val_le arg arg_succ succ_fs val_cof limit_fs)


theorem read_root (s : Base P b) (hs : standard N)
    (hn : N.take P.length = P) (hl : P.length < N.length) (hc : col N P.length = (1,1,0))
    (hd : ∀ i, P.length < i → i < N.length → 2 ≤ entry N 0 i)
    (hu : ∀ j k, P.length ≤ j → j < N.length → upg N j = some k → P.length ≤ k)
    (hv : ∀ ρ, Cons N ρ → ρ.v P.length = one ∧
      (children N P.length).map (cnt N ρ P.length) = summands t)
    (hg : Large P t) (ho : isOT (part t) = true) :
    Snoc.arg N = app (Snoc.arg P) (part t) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hp := List.length_pos_iff.mpr s.atomic.1
  have h0 := e0_of_col hc
  have hx := (Woods.Seat.start hi s.atomic hn).parent h0
  have stay (j i : Nat) (hj : P.length < j) (hj' : j < N.length)
      (he : par N 0 j = some i) : P.length ≤ i := by
    obtain ⟨_,_,hh⟩ := (par0_spec _).mp he
    by_contra! hn
    have := hh _ hn hj
    have := hd _ hj hj';omega
  have hb : Boundary N P.length := by
    refine ⟨hp,hl.le,Graft.previous hp h0 (e2_of_col hc),hu,?_⟩
    intro j i hj hj' he
    rcases hj.eq_or_lt with rfl|hj
    · rw [hx] at he;exact .inl (Option.some.inj he).symm
    exact .inr (stay _ _ hj hj' he)
  have hk : children N 0 = children P 0 ++ [P.length] := by
    apply children_eq_of
    · exact List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
        fun j hj k hk => by rw [List.mem_singleton.mp hk];exact (mem_children hj).2⟩
    intro j
    rw [List.mem_append,List.mem_singleton,mem_children_iff]
    rcases lt_trichotomy j P.length with hj|rfl|hj
    · rw [← par_take _ _ _ hj,hn];simp only [hj,hj.ne,hj.trans hl,true_and,or_false]
    · simp [hx,hl]
    simp only [hj.not_gt,hj.ne',false_and,or_self,iff_false]
    exact fun h => hp.not_ge (stay _ _ hj h.1 h.2)
  have he := prefix_terms hb hn hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  obtain ⟨h1,h2⟩ := hv _ (consistent hs.1 hs.2)
  unfold Snoc.arg
  rw [hk,List.map_append,he,List.map_singleton,Lift.clean (e2_of_col hc),
    (consistent hs.1 hs.2 _ hl).1,oRhs,h1,h2,Mountain.total (isOT_arg ho)]
  rw [show sf (psi one t z) = part t from sf_ot ho]
  exact Weak.fold ((raw_form _).append (.of_ot ho) hg)

theorem raw (f : Face R t) (s : Base P b) (h : Large P t) (hs : standard (P++R))
    (ho : isOT (part t) = true) : Snoc.arg (P++R) = app (Snoc.arg P) (part t) := by
  have hw : Window P R (P++R) := ⟨List.take_length,fun hn => (lt_irrefl _ hn).elim⟩
  refine read_root s hs hw.pre (by simp [f.block.pos]) (hw.start f.block)
    (fun _ => hw.deep f.block) (f.read hw s.atomic hs (consistent hs.1 hs.2)).1
    (fun _ hc => (f.read hw s.atomic hs hc).2) h ho

def put (R P M : Mat) := slice 1 (P++R) M

theorem len (R P M : Mat) : (put R P M).length = (P++R).length + M.length :=
  slice_length _ _ _

theorem ground (f : Face R t) (P : Mat) (ht : Tree M x) :
    Woods.Ground (put R P M) (P++R) M 1 :=
  ⟨(len _ _ _).ge,by rw [← len,List.take_length];rfl,by simp [f.block.pos],Tower.inv ht,
    by rw [len];intro h;omega⟩

theorem window (f : Face R t) (P : Mat) (ht : Tree M x) : Window P R (put R P M) := by
  refine ⟨by rw [put,slice_shift,List.take_left],?_⟩
  intro hl
  have he := (ground f P ht).at_row (i:=0) (by rw [len] at hl;omega)
  rw [Nat.add_zero,(Tower.inv ht).e00] at he; exact he

def unit (R M : Mat) := R ++ TRIO.shiftr01 2 0 M

theorem form (R P M : Mat) : put R P M = P ++ unit R M := by
  rw [put,slice_shift,List.append_assoc];rfl

theorem shape (hr : Block R) (M : Mat) : Block (unit R M) := by
  unfold unit
  refine ⟨by simp [hr.pos],?_,?_⟩
  · rw [← col_take _ hr.pos,List.take_left];exact hr.head
  intro j hj hl
  by_cases h : j < R.length
  · rw [← entry_take _ _ h,List.take_left];exact hr.rest _ hj h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [List.length_append] at hl
  rw [Ytosk.Inverse.Blocks.ent_right]
  have hi : i < M.length := by simpa [TRIO.shiftr01] using hl
  rw [← Groups.lift_shift]
  have := Woods.lift_entry 2 hi
  omega

theorem large (hr : Block R) (hg : Fixed.Large P) (M : Mat) : Fixed.Large (put R P M) := by
  rw [form];exact Blocks.large hg (shape hr M)


theorem attached (f : Face R t) (s : Base P b) (h : Large P (app t x))
    (hs : standard (put R P M)) (ht : Tree M x) (ho : isOT (part (app t x)) = true) :
    Snoc.arg (put R P M) = app (Snoc.arg P) (part (app t x)) := by
  let N := put R P M
  have hw := window f P ht
  have hg := ground f P ht
  have hl : N.length = (P++R).length+M.length := len _ _ _
  have hh : P.length < (P++R).length := by simp [f.block.pos]
  refine read_root s hs hw.pre (hh.trans_le hw.le) (hw.start f.block) ?_ ?_ ?_ h ho
  · intro i hi hi'
    by_cases he : i < (P++R).length
    · exact hw.deep f.block hi he
    exact hg.at_row_pos (le_of_not_gt he) (by rwa [← len])
  · intro j k hj hj' hu
    by_cases he : j < (P++R).length
    · exact (f.read hw s.atomic hs (consistent hs.1 hs.2)).1 j k hj he hu
    have := (hg.source (le_of_not_gt he) (by rwa [← len]) hu).1;omega
  intro ρ hc
  obtain ⟨_,hv,hk⟩ := f.read hw s.atomic hs hc
  have he := hg.terms (hw.seat f.block s.atomic hs) ht hc
  have hsplit : children N P.length = children (P++R) P.length ++
      Woods.list N P.length (P++R).length ((P++R).length+M.length) := by
    apply eq_of_sorted_mem _ _ (children_sorted _ _)
    · refine List.pairwise_append.mpr ⟨children_sorted _ _,Woods.sorted ..,?_⟩
      intro j hj i hi
      exact (mem_children hj).2.trans_le (Woods.mem.mp hi).2.1
    intro j
    rw [mem_children_iff,List.mem_append,mem_children_iff,Woods.mem,hl]
    by_cases hj : j < (P++R).length
    · unfold N;rw [← par_take _ _ _ hj,hw.take]
      simp only [hj,show j < (P++R).length+M.length by omega,hj.not_ge];tauto
    simp only [hj,le_of_not_gt hj];tauto
  refine ⟨hv,?_⟩
  unfold N at hsplit
  rw [hsplit,List.map_append,hk,summands_app]
  exact congrArg (_ ++ ·) he

#print axioms raw
#print axioms attached
end Face
end Blocks
end Ytosk.Inverse.Weak


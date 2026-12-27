import Inverse.WeakFaceRead

/-! # Bounds which survive adding a column at depth two -/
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


structure Level (t : T) : Prop where
  ot : isOT (part t) = true
  pos : threshold ≤ t
  lt : t < app threshold (part threshold)
  parts : ∀ q ∈ Ytosk.comps z t, q ≤ t

theorem initial : Level threshold := ⟨by decide,le_rfl,by decide,by decide⟩

theorem Level.small (h : Level t) : t ≤ Higher.ceiling :=
  h.lt.le.trans (by decide)

theorem Level.bound (h : Level t) (s : Base P b) (hg : Large P t) (hl : threshold ≤ b) :
    t < app b (part t) := by
  rcases hl.eq_or_lt with rfl|hl
  · apply h.lt.trans_le
    rcases h.pos.eq_or_lt with he|he
    · rw [he]
    exact ((app_lt_app_left_iff _).mpr (Low.part_lt he)).le
  rcases h.pos.eq_or_lt with he|he
  · exact he.symm.le.trans_lt (hl.trans_le (le_app_self _ _))
  exact (h.lt.trans (app_lt_of_lt hl (fun q hq =>
    ((head_le_self _).trans_lt (Low.part_lt he)).trans_le (s.ge hg q hq)))).trans_le (le_app_self _ _)

theorem Level.valid (h : Level t) (s : Base P b) (hg : Large P t) (hl : threshold ≤ b) :
    isOT (Low.val b t) = true := by
  have hh := s.tree.data.2.2.ot
  have ha := isOT_app_of (isOT_arg hh) h.ot (s.ge hg)
  have he := h.bound s hg hl
  refine isOT_psi_iff.mpr ⟨rfl,ha,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh _ hq).trans_le (le_app_self _ _)
  have hm : q = t ∨ q ∈ comps z t ∨ q = z := by simpa [part,comps,one,Ytosk.lt] using hq
  rcases hm with rfl|hm|rfl
  · exact he
  · exact (h.parts _ hm).trans_lt he
  exact (z_le _).trans_lt he

theorem Level.more_lt (h : Level t) (hx : x ≤ Om one) :
    app t x < app threshold (part threshold) :=
  app_lt_of_lt h.lt (fun q hq => ((head_le_self _).trans hx).trans_lt
    ((show ∀ q ∈ summands (app threshold (part threshold)), Om one < q by decide) q hq))

theorem Level.add (h : Level t) (hr : r ≤ 1) (ha : ∀ q ∈ summands t, Om (natT r) ≤ q) :
    Level (app t (Om (natT r))) := by
  have ho : isOT (Om (natT r)) = true := by interval_cases r <;> decide
  have he : Om (natT r) ≤ Om one := by interval_cases r <;> decide
  have hx := isOT_app_of (isOT_arg h.ot) ho (fun q hq => (head_le_self _).trans (ha q hq))
  have hl := le_app_self t (Om (natT r))
  refine ⟨?_,h.pos.trans hl,h.more_lt he,?_⟩
  · refine isOT_psi_iff.mpr ⟨isOT_one,hx,rfl,z_le _,?_⟩
    intro q hq
    rw [comps_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (comps_lt h.ot _ hq).trans_le hl
    exact ((show ∀ q ∈ comps one (Om (natT r)), q < threshold by interval_cases r <;> decide) q hq).trans_le
      (h.pos.trans hl)
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (h.parts _ hq).trans hl
  exact ((show ∀ q ∈ comps z (Om (natT r)), q ≤ threshold by interval_cases r <;> decide) q hq).trans
    (h.pos.trans hl)

theorem Level.succ (h : Level t) : Level (app t one) := by
  apply h.add (r := 0) (by decide)
  intro q hq
  apply one_le_of_ne_z
  clear h
  induction t with
  | z => contradiction
  | psi a b c _ _ ih =>
    rcases List.mem_cons.mp hq with rfl|he
    · simp
    exact ih he

structure Raised (t : T) : Prop extends Level t where
  tall : ∀ q ∈ summands t, Om one ≤ q


theorem Raised.add (h : Raised t) : Raised (app t (Om one)) := by
  refine ⟨h.toLevel.add (r:=1) (by decide) h.tall,?_⟩
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact h.tall _ hq
  rw [show q = Om one from List.mem_singleton.mp hq]

theorem Raised.part_ot (g : Raised t) (ht : Tree M x) : isOT (part (app t x)) = true := by
  have hl := val_lt_Om1 (Tower.val ht)
  have hx := ht.data.2.2.ot
  have ho := isOT_app_of (isOT_arg g.ot) hx
    (fun q hq => ((head_le_self _).trans hl.le).trans (g.tall _ hq))
  refine isOT_psi_iff.mpr ⟨isOT_one,ho,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app,comps_nil_of_lt_Om hx hl,List.append_nil] at hq
  exact (comps_lt g.ot _ hq).trans_le (le_app_self _ _)

theorem Raised.ot_val (g : Raised t) (s : Base P b) (h : Large P (app t x)) (hl : threshold ≤ b)
    (ht : Tree M x) (hg : x < Low.val b (app t x)) : isOT (Low.val b (app t x)) = true := by
  have hh := s.tree.data.2.2.ot
  have hx := ht.data.2.2.ot
  have hv := val_lt_Om1 (Tower.val ht)
  have ha := isOT_app_of (isOT_arg hh) (g.part_ot ht) (s.ge h)
  have he : app t x < app b (part (app t x)) :=
    app_lt_of_lt (g.toLevel.bound s (h.mono (le_app_self _ _)) hl |>.trans_le (by
      rcases (le_app_self t x).eq_or_lt with he|he
      · rw [← he]
      exact ((app_lt_app_left_iff _).mpr (Low.part_lt he)).le)) (by
        intro q hq
        rw [summands_app] at hq
        apply ((head_le_self _).trans_lt hv).trans_le
        rcases List.mem_append.mp hq with hq|hq
        · exact s.large _ hq
        rw [show q = part (app t x) from List.mem_singleton.mp hq]
        exact part_le _)

  refine isOT_psi_iff.mpr ⟨rfl,ha,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh _ hq).trans_le (le_app_self _ _)
  have hm : q = app t x ∨ q ∈ comps z (app t x) ∨ q = z := by
    simpa [part,comps,one,Ytosk.lt] using hq
  rcases hm with rfl|hm|rfl
  · exact he
  · rw [comps_app] at hm
    rcases List.mem_append.mp hm with h'|h'
    · exact (g.parts _ h').trans_lt ((le_app_self _ _).trans_lt he)
    cases x with
    | z => contradiction
    | psi a d c =>
      have hle := lt_of_le_of_lt (head_le_self _) hg
      change psi a d z < psi z (app b _) z at hle
      rcases psi_lt_psi.mp hle with h0 | ⟨rfl,h0⟩ | ⟨_,_,h0⟩
      · exact (not_lt_z _ h0).elim
      · exact (comps_tail_le hx (le_refl (psi z d z)) q h').trans_lt h0
      exact (not_lt_z _ h0).elim
  exact (z_le _).trans_lt he


structure Ready (R : Mat) (t : T) : Prop where
  face : Face R t
  level : Raised t
  tree : ∀ {P b}, Fixed.Large P → Base P b → threshold ≤ b → Large P t →
    standard (P++R) → Tree (P++R) (Low.val b t)

theorem quad : Ready Quad.block threshold :=
  ⟨quad_face,⟨initial,by decide⟩,Quad.tree⟩

structure Extension (R : Mat) (t : T) : Prop where
  face : Face R t
  level : Level t
  high : TRIO.seqlex [(1,1,0),(2,1,0)] R
  std : ∀ {A}, Edge R A → standard (A.1 ++ R)
  tree : ∀ {A b}, Edge R A → Base A.1 b → Large A.1 t → Tree (A.1++R) (Low.val b t)

theorem Extension.adjoin (e : Extension R t) (h : Edge R A) (s : Base A.1 b) (hl : Large A.1 t) :
    Base (A.1++R) (app b (part t)) ∧ Large (A.1++R) t := by
  have he := raw e.face s hl (e.std h) e.level.ot
  have hh : Large (A.1++R) t := by
    unfold Low.Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl _ hq
    rw [show q = part t from List.mem_singleton.mp hq]
  exact ⟨⟨(Blocks.large h.large e.face.block).atomic,e.tree h s hl,
    fun q hq => (part_le _).trans (hh q hq)⟩,hh⟩

theorem Extension.step (e : Extension R t) : Higher.Step R t :=
  ⟨e.face.block,e.level.small,e.level.pos,e.high,e.std,fun h s hl => ⟨_,e.adjoin h s hl⟩⟩

theorem Extension.exact (e : Extension R t) : Exact R t := by
  refine ⟨Higher.rule e.step,?_⟩
  intro A b h s
  have hh : Certified A.1 := by unfold Certified;rw [s.tree.eval];exact s.tree
  exact (e.adjoin h s (Higher.strong e.step h hh)).1

theorem earlier {c : Nat × Nat × Nat} (h : Edge (R++[c]) A) : Edge R A :=
  ⟨h.large,fun Q hn hl hu => h.clean Q hn hl (TRIO.seqlex_trans hu
    ((TRIO.seqlex_append_cancel _).mpr (TRIO.seqlex_prefix (by simp) R))),h.above⟩

theorem Extension.grow (e : Extension R t) (h : Edge (R++[(2,0,0)]) A) :
    standard (A.1++(R++[(2,0,0)])) := by
  rw [← List.append_assoc]
  apply Copies.grow h.large e.face.block (e.std (earlier h))
  rintro ⟨Q,hq⟩
  have hn : Q ≠ [] := by
    rintro rfl
    rw [List.nil_append] at hq
    have hi := ((sInvX_std' A.2.1).resolve_left A.2.2).e00
    rw [hq,e0_of_col e.face.block.head] at hi;contradiction
  apply h.clean Q hn
  · rw [hq];exact TRIO.seqlex_prefix (List.length_pos_iff.mp e.face.block.pos) _
  rw [hq,TRIO.seqlex_append_cancel]
  exact TRIO.seqlex_prefix (by simp) _

theorem Extension.succ (e : Extension R t) : Extension (R++[(2,0,0)]) (app t one) := by
  have f : Face (R++[(2,0,0)]) (app t one) := e.face.add (by decide : 0 ≤ 1)
  refine ⟨f,e.level.succ,TRIO.seqlex_trans e.high (TRIO.seqlex_prefix (by simp) _),e.grow,?_⟩
  intro A b h s hl
  have hs := e.grow h
  have hr : Roots (A.1++(R++[(2,0,0)])) (Low.val b (app t one)) :=
    s.extend (Blocks.large h.large f.block).atomic hs.1 hs.2 (raw f s hl hs e.level.succ.ot)
      (e.level.succ.valid s hl (Upper.lower s h.above))
  rw [← List.append_assoc] at hs hr ⊢
  exact at_succ e.exact (earlier h) s hs hr

#print axioms Extension.succ
#print axioms Extension.exact
end Face
end Blocks
end Ytosk.Inverse.Weak


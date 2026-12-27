import Inverse.WeakFaceLevel

/-! # Certifying shifted forests uniformly over the initial block -/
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


def image (t b x : T) := Low.val b (app t x)

def Below (t b x : T) := ∀ y, y ≤ x → y < image t b y

theorem Below.of_le (t : T) (h : x ≤ psi z b z) : Below t b x := by
  intro y hy
  apply (hy.trans h).trans_lt
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [part])⟩)

theorem Below.mono (h : Below t b x) (hy : y ≤ x) : Below t b y :=
  fun _ he => h _ (he.trans hy)

theorem mono (t : T) (h : x < y) : app t x < app t y :=
  (app_lt_app_left_iff _).mpr h

theorem weak (t : T) (h : x ≤ y) : app t x ≤ app t y :=
  h.elim (fun hl => (mono t hl).le) (fun he => he ▸ le_rfl)

theorem series_succ' (P R M : Mat) (n : Nat) :
    series P (unit R M) (n+1) = put R (series P (unit R M) n) M := by
  rw [series_succ,form]

theorem move (R P : Mat) (h : Third.Moves M) (n : Nat) :
    expand (put R P M) n = put R P (expand M n) := by
  obtain ⟨h',e⟩ := h.graft_step (P := [])
  change expand (graft (P++R) (graft [] M)) n = graft (P++R) (graft [] (expand M n))
  rw [h'.graft_step.2,e]

theorem duplicate (hr : Block R) (P : Mat) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (n : Nat) : expand (put R P M) n = series P (unit R (expand M 1)) n := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have he : put R P M = put R P (expand M 1) ++ [(2,0,0)] := by
    conv_lhs => rw [hd]
    simp [form,unit,TRIO.shiftr01,List.append_assoc]
  rw [he,form,repeat_step (shape hr _)]

variable (g : Ready R t)
include g

theorem after (hg : Fixed.Large P) (s : Base P b) (h : Large P (app t x))
    (ht : Tree M x) (hv : Tree (put R P M) (image t b x)) :
    Base (put R P M) (app b (part (app t x))) ∧ Large (put R P M) (app t x) := by
  have he := attached g.face s h ⟨hv.data.1,hv.data.2.1⟩ ht (g.level.part_ot ht)
  have hl : Large (put R P M) (app t x) := by
    unfold Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part (app t x) from List.mem_singleton.mp hq]
  exact ⟨⟨(large g.face.block hg _).atomic,hv,
    fun q hq => (part_le _).trans (hl q hq)⟩,hl⟩

theorem iterate (ht : Tree M x)
    (ih : ∀ {Q : Mat} {c : T}, Fixed.Large Q → Base Q c → threshold ≤ c →
      Large Q (app t x) → Below t c x → standard (put R Q M) → Tree (put R Q M) (image t c x))
    (hg : Fixed.Large P) (s : Base P b) (hl : threshold ≤ b)
    (h : Large P (app t x)) (hb : Below t b x)
    (hs : ∀ n, standard (series P (unit R M) n)) (n : Nat) :
    Fixed.Large (series P (unit R M) n) ∧ Base (series P (unit R M) n) (arg b (app t x) n) ∧
    threshold ≤ arg b (app t x) n ∧ Large (series P (unit R M) n) (app t x) ∧
    Below t (arg b (app t x) n) x := by
  induction n with
  | zero =>
    simp [series,arg,mulT,app_z_right]
    exact ⟨hg,s,hl,h,hb⟩
  | succ n ind =>
    obtain ⟨hg',s',hl',h',hb'⟩ := ind
    have hx := hs (n+1)
    rw [series_succ'] at hx
    rw [series_succ',arg_succ]
    have hh := after g hg' s' h' ht (ih hg' s' hl' h' hb' hx)
    exact ⟨large g.face.block hg' _,hh.1,hl'.trans (le_app_self _ _),hh.2,Below.of_le t (hb' x le_rfl).le⟩

theorem build (ht : Tree M x) (hg : Fixed.Large P) (s : Base P b) (hl : threshold ≤ b)
    (h : Large P (app t x)) (hb : Below t b x)
    (hs : standard (put R P M)) : Tree (put R P M) (image t b x) := by
  induction ht generalizing P b with
  | @node M x f std ne hr kids lt co ih =>
    have ht : Tree M x := .node f std ne hr kids lt co
    have hv : Roots (put R P M) (image t b x) :=
      s.extend (large g.face.block hg _).atomic hs.1 hs.2 (attached g.face s h hs ht (g.level.part_ot ht)) (g.level.ot_val s h hl ht (hb _ le_rfl))
    have he (n : Nat) : standard (expand (put R P M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    by_cases hn : M = []
    · subst M
      have hz : x = z := ht.eval.symm
      rw [hz,app_z_right] at h
      rw [show put R P [] = P++R by simp [put,slice_shift,TRIO.shiftr01],image,hz,app_z_right]
      exact g.tree hg s hl h ((window g.face P ht).front hs)
    by_cases hz : col M (M.length-1) = (0,0,0)
    · have hx : app t x = app (app t (f 1)) one := by
        rw [Groups.successor ht hn hz,(kids 1 hn).eval,app_assoc]
      have hi := iterate g (kids 1 hn) (fun {Q c} => ih 1 hn (P := Q) (b := c))
        hg s hl (h.mono (mono t (lt 1 hn)).le) (hb.mono (lt 1 hn).le)
        (fun n => by rw [← duplicate g.face.block _ hn hz]; exact he _)
      have hc : Ytosk.cof (image t b x) = .omega := by rw [image,hx]; exact val_cof _ _ (cof_succ_arg _ _)
      refine .node (fun n => psi z (arg b (app t (f 1)) n) z) hs.1 hs.2 hv ?_ ?_ ?_
      · intro n _
        rw [duplicate g.face.block _ hn hz]; exact (hi n).2.1.tree
      · intro n _
        have hh := (fs_ot_lt hv.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
        rw [image,hx,succ_fs] at hh
        rwa [image,hx]
      intro y hy hu
      obtain ⟨n,hh⟩ := fs_cof_omega _ hv.ot hc _ hy hu
      rw [image,hx,succ_fs] at hh
      exact ⟨n,hh.le⟩
    have hm := Peel.move (⟨M,std,ne⟩ : trio.State) hn hz
    refine .node (fun n => image t b (f n)) hs.1 hs.2 hv ?_ (fun n _ => val_lt b (mono t (lt n hn))) ?_
    · intro n _
      have hh := he n
      rw [move R _ hm] at hh ⊢
      exact ih n hn hg s hl (h.mono (mono t (lt n hn)).le) (hb.mono (lt n hn).le) hh
    intro y hy hu
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hn hz
    have hf := limit_fs b (show app t x ≠ z from fun h => hx (app_eq_z h).2)
      ((cof_app _ hx).trans hc)
    obtain ⟨j,hj⟩ := fs_cof_omega _ hv.ot (hf 0).1 _ hy hu
    rw [image,(hf j).2,fs_app _ hx] at hj
    have hh := fs_ot_lt hr.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
    obtain ⟨n,hv'⟩ := co _ hh.1 hh.2
    exact ⟨n,hj.le.trans (val_le b (weak t hv'))⟩


omit g

def top (R P : Mat) := P++R++[(2,1,0)]
def bound (t : T) := app t (Om one)
def argument (t b : T) := app b (part (bound t))
def ceiling (t b : T) := psi z (argument t b) z

theorem limit_expand (hr : Block R) (ha : Atomic P) (hs : standard (top R P)) (n : Nat) :
    expand (top R P) n = (List.range n).flatMap (fun k =>
      (P++R).map (fun c => (c.1+k*2,c.2))) := by
  have hlen : (top R P).length = (P++R).length+1 := by simp [top,Nat.add_assoc]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hp := List.length_pos_iff.mpr ha.1
  have hw : Window P R (top R P) :=
    ⟨List.take_left,fun _ => e0_of_col (Ytosk.Inverse.Blocks.col_right _ [(2,1,0)] 0)⟩
  have hc : col (top R P) (P++R).length = (2,1,0) := Ytosk.Inverse.Blocks.col_right _ [(2,1,0)] 0
  have hm : 0 < (P++R).length := by simp [hp]
  have hr := (hw.seat hr ha hs).parent_one hi (by omega) hc

  have he : (top R P).length - 1 = (P++R).length := by omega
  have ht : TRIO.srow (top R P) ((top R P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col hc,e1_of_col hc]
    rfl
  have hx : par (top R P) (TRIO.srow (top R P) ((top R P).length - 1)) ((top R P).length - 1) =
      some 0 := by rwa [ht,he]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hc] at this; contradiction) hx, ht,he]
  have hcopy (k : Nat) : TRIO.gcopy (top R P) 0 ((P++R).length) 2 0 k =
      (P++R).map (fun c => (c.1+k*2,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < (P++R).length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (top R P) j = (P++R)[j] := by
      rw [← col_take _ hl,top,List.take_left]
      rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];rfl
    exact congrArg (fun c => (c.1+k*2,c.2)) hcol
  simp only [List.length_append] at hcopy hc
  simp [← entry_eq,hi.e00,e0_of_col hc,TRIO.gexp,TRIO.gcopies,hcopy]

theorem limit_step (hr : Block R) (ha : Atomic P) (hs : standard (top R P)) (n : Nat) :
    expand (top R P) (n+1) = put R P (expand (top R P) n) := by
  rw [limit_expand hr ha hs,limit_expand hr ha hs, Nat.add_comm n 1, List.range_add,
    List.flatMap_append,List.flatMap_map,put,Groups.slice_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]


def tower (t b : T) : Nat → T
  | 0 => z
  | n+1 => image t b (tower t b n)

theorem below (t b : T) (n : Nat) : Below t b (tower t b n) := by
  induction n with
  | zero => exact Below.of_le t (z_le _)
  | succ n ih =>
    intro y hy
    rcases le_or_gt y (tower t b n) with h|h
    · exact ih _ h
    exact hy.trans_lt (Low.val_lt b (mono t h))

theorem pass (t : T) : bound t ≠ z ∧ cof (bound t) = .big z := by
  refine ⟨fun he => (show Om one ≠ z by decide) (app_eq_z he).2,?_⟩
  rw [bound,cof_app _ (by decide : Om one ≠ z)];rfl

theorem limit_cof (t b : T) : cof (ceiling t b) = .omega := by
  have hn : argument t b ≠ z := fun he => (show part (bound t) ≠ z by simp [part]) (app_eq_z he).2
  have hh : isSucc (argument t b) = false := by
    rw [argument,isSucc_app _ (by simp [part] : part (bound t) ≠ z)]; rfl
  rw [ceiling,cof,if_neg hn,if_neg (by rw [hh]; decide),argument,
    cof_app _ (by simp [part] : part (bound t) ≠ z),part,cof_psi_pass (pass t).1 (pass t).2 (by decide)]
  rfl

theorem limit_fs_eq (t b : T) (n : Nat) : fs (ceiling t b) (natT n) = tower t b (n+1) := by
  have hn : argument t b ≠ z := fun he => (show part (bound t) ≠ z by simp [part]) (app_eq_z he).2
  have hc : cof (argument t b) = .big z := by
    rw [argument,cof_app _ (by simp [part] : part (bound t) ≠ z),part,cof_psi_pass (pass t).1 (pass t).2 (by decide)]
  have he (x : T) : fs (argument t b) x = app b (part (app t x)) := by
    rw [argument,fs_app _ (by simp [part] : part (bound t) ≠ z),part,fs_psi_pass (pass t).1 (pass t).2 (by decide),bound,fs_app _ (by decide : Om one ≠ z)]; rfl
  have hg : gam z (argument t b) n = tower t b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih]; rfl
  rw [ceiling,fs_psi_diag hn hc (by decide),hg,he]; rfl



include g
theorem limit_kid (hg : Fixed.Large P) (s : Base P b) (h : Large P (bound t))
    (hl : threshold ≤ b) (hs : standard (top R P)) (n : Nat) :
    Tree (expand (top R P) n) (tower t b n) := by
  induction n with
  | zero =>
    rw [limit_expand g.face.block s.atomic hs]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have hh : standard (expand (top R P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [limit_step g.face.block s.atomic hs] at hh ⊢
    exact build g ih hg s hl (h.mono (mono t (val_lt_Om1 (Tower.val ih))).le) (below t _ _) hh


theorem Ready.next : Ready (R++[(2,1,0)]) (bound t) := by
  have f : Face (R++[(2,1,0)]) (bound t) := g.face.add (by decide : 1 ≤ 1)
  have l : Raised (bound t) := g.level.add
  refine ⟨f,l,?_⟩
  intro P b hg s hl h hs
  have hr : Roots (P++(R++[(2,1,0)])) (ceiling t b) :=
    s.extend (Blocks.large hg f.block).atomic hs.1 hs.2 (raw f s h hs l.ot)
      (l.toLevel.valid s h hl)
  rw [← List.append_assoc] at hs hr ⊢
  change Tree (top R P) (ceiling t b)
  refine .node (tower t b) hs.1 hs.2 hr (fun n _ => limit_kid g hg s h hl hs n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← limit_fs_eq]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hu
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot (limit_cof t b) _ hy hu
  rw [limit_fs_eq] at he
  exact ⟨n+1,he.le⟩

#print axioms build
#print axioms Ready.next
end Face
end Blocks
end Ytosk.Inverse.Weak


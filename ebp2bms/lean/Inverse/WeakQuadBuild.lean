import Inverse.WeakQuadStep

/-! # Rank certificates for a forest attached to the first Fan threshold -/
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

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}

open Groups (slice slice_length slice_shift liftBy)
namespace Tail

open Low (Large val part_le val_lt val_le arg arg_succ succ_fs val_cof limit_fs)

def image (b x : T) := Low.val b (app threshold x)

theorem after (hg : Fixed.Large P) (s : Base P b) (h : Large P (app threshold x))
    (ht : Tree M x) (hv : Tree (put P M) (image b x)) :
    Base (put P M) (app b (part (app threshold x))) ∧ Large (put P M) (app threshold x) := by
  have he := raw s h ⟨hv.data.1,hv.data.2.1⟩ ht (part_ot ht)
  have hl : Large (put P M) (app threshold x) := by
    unfold Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    rw [show q = part (app threshold x) from List.mem_singleton.mp hq]
  exact ⟨⟨(large hg _).atomic,hv,
    fun q hq => (part_le _).trans (hl q hq)⟩,hl⟩

theorem iterate (ht : Tree M x)
    (ih : ∀ {Q : Mat} {c : T}, Fixed.Large Q → Base Q c → threshold ≤ c →
      Large Q (app threshold x) → Below c x → standard (put Q M) → Tree (put Q M) (image c x))
    (hg : Fixed.Large P) (s : Base P b) (hl : threshold ≤ b)
    (h : Large P (app threshold x)) (hb : Below b x)
    (hs : ∀ n, standard (series P M n)) (n : Nat) :
    Fixed.Large (series P M n) ∧ Base (series P M n) (arg b (app threshold x) n) ∧
    threshold ≤ arg b (app threshold x) n ∧ Large (series P M n) (app threshold x) ∧
    Below (arg b (app threshold x) n) x := by
  induction n with
  | zero =>
    simp [series,arg,mulT,app_z_right]
    exact ⟨hg,s,hl,h,hb⟩
  | succ n ind =>
    obtain ⟨hg',s',hl',h',hb'⟩ := ind
    have hx := hs (n+1)
    rw [series_succ] at hx
    rw [series_succ,arg_succ]
    have hh := after hg' s' h' ht (ih hg' s' hl' h' hb' hx)
    exact ⟨large hg' _,hh.1,hl'.trans (le_app_self _ _),hh.2,Below.of_le (hb' x le_rfl).le⟩

theorem build (ht : Tree M x) (hg : Fixed.Large P) (s : Base P b) (hl : threshold ≤ b)
    (h : Large P (app threshold x)) (hb : Below b x)
    (hs : standard (put P M)) : Tree (put P M) (image b x) := by
  induction ht generalizing P b with
  | @node M x f std ne hr kids lt co ih =>
    have ht : Tree M x := .node f std ne hr kids lt co
    have hv : Roots (put P M) (image b x) :=
      s.extend (large hg _).atomic hs.1 hs.2 (raw s h hs ht (part_ot ht)) (ot s h hl ht (hb _ le_rfl))
    have he (n : Nat) : standard (expand (put P M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    by_cases hn : M = []
    · subst M
      have hz : x = z := ht.eval.symm
      rw [hz,app_z_right] at h
      rw [show put P [] = limit P by simp [put,slice_shift,TRIO.shiftr01],image,hz,app_z_right]
      exact Quad.tree hg s hl h (front hs)
    by_cases hz : col M (M.length-1) = (0,0,0)
    · have hx : app threshold x = app (app threshold (f 1)) one := by
        rw [Groups.successor ht hn hz,(kids 1 hn).eval,app_assoc]
      have hi := iterate (kids 1 hn) (fun {Q c} => ih 1 hn (P := Q) (b := c))
        hg s hl (h.mono (mono (lt 1 hn)).le) (hb.mono (lt 1 hn).le)
        (fun n => by rw [← duplicate _ hn hz]; exact he _)
      have hc : Ytosk.cof (image b x) = .omega := by rw [image,hx]; exact val_cof _ _ (cof_succ_arg _ _)
      refine .node (fun n => psi z (arg b (app threshold (f 1)) n) z) hs.1 hs.2 hv ?_ ?_ ?_
      · intro n _
        rw [duplicate _ hn hz]; exact (hi n).2.1.tree
      · intro n _
        have hh := (fs_ot_lt hv.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
        rw [image,hx,succ_fs] at hh
        rwa [image,hx]
      intro y hy hu
      obtain ⟨n,hh⟩ := fs_cof_omega _ hv.ot hc _ hy hu
      rw [image,hx,succ_fs] at hh
      exact ⟨n,hh.le⟩
    have hm := Peel.move (⟨M,std,ne⟩ : trio.State) hn hz
    refine .node (fun n => image b (f n)) hs.1 hs.2 hv ?_ (fun n _ => val_lt b (mono (lt n hn))) ?_
    · intro n _
      have hh := he n
      rw [move _ hm] at hh ⊢
      exact ih n hn hg s hl (h.mono (mono (lt n hn)).le) (hb.mono (lt n hn).le) hh
    intro y hy hu
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hn hz
    have hf := limit_fs b (show app threshold x ≠ z from fun h => hx (app_eq_z h).2)
      ((cof_app _ hx).trans hc)
    obtain ⟨j,hj⟩ := fs_cof_omega _ hv.ot (hf 0).1 _ hy hu
    rw [image,(hf j).2,fs_app _ hx] at hj
    have hh := fs_ot_lt hr.ot ⟨isOT_natT j,by rw [hc]; exact ⟨j,rfl⟩⟩
    obtain ⟨n,hv'⟩ := co _ hh.1 hh.2
    exact ⟨n,hj.le.trans (val_le b (weak hv'))⟩

#print axioms build
end Tail
end Quad
end Ytosk.Inverse.Weak

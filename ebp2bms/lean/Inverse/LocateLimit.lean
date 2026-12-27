import Inverse.LocateLadder

/-! # Direct closure at the entire family of limit exponents, including its endpoint -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top F chunk push)
open Continuity
open Stack (Tree Roots)
open BMRank (rank)
variable {x : T}
open Groups (Small Placed Sound piece pieces arg label pack Bounded)
variable {L R : List (Mat × T)} {S : trio.State} {y : T}
namespace Fan
open Logarithm (exponent omega_reflect)
open Ytosk.Inverse.Fan (ceiling summit segment summit_tree)

theorem inner (hx : isOT x = true) (hl : x < ceiling) (k : Nat) :
    ∃ M, Trace k M ∧ evaluate M = F k (omega x) := by
  rcases (z_le x).eq_or_lt with rfl|hn
  · exact ⟨_,(Marker.initial k).1,(Marker.initial k).2.trans (Marker.start k)⟩
  obtain ⟨h,he,_⟩ := encode_data hx hn hl k
  exact ⟨_,h,he⟩

theorem ladder_of_power (ht : Trace k M) (hx : isOT x = true) (hl : x ≤ ceiling)
    (hc : cof x = .omega) (he : evaluate M = F k (omega x)) (hm : Third.Moves M)
    (hout : ∀ n, Trace k (expand M n)) : Ladder k M := by
  have hs : Small k x := ⟨hx,hl.trans_lt
    (summit_tree.eval.symm.trans_lt (top_trace.mono (Nat.zero_le k)).line.bound)⟩
  have hn : z < x := (z_le _).lt_of_ne (by rintro rfl;contradiction)
  have hv : cof (evaluate M) = .omega := by
    rw [he]
    exact (Normal.omega_psi z (Third.continuity (hs.limit hn) (k+1)).1 0).1
  refine ⟨ht,hm,hv,?_,?_,hout⟩
  · rw [he]
    exact Marker.fixed _ (one_le_of_ne_z hs.positive.ne') (hs.outer hn).outer
  intro n
  obtain ⟨a,ha⟩ := (roundTrip_iff (D := ⟨_,ht.line.last.std⟩)).mp ht.round
  have hh := val_unique (evaluate_val ht.line.last.std.1 ht.line.last.std.2) ha.sound
  have hv' : cof (readTerm a.1) = .omega := hh ▸ hv
  obtain ⟨y,hy,hb,hy'⟩ := step_power hx hl hc (hh.symm.trans he) n
  obtain ⟨N,hN,hN'⟩ := inner hy (hb.trans_le hl) k
  have hu : Small k y := ⟨hy,hb.trans hs.bound⟩
  refine ⟨N,hN,by rw [hh,bracket_eq hv',hy',hN'],?_⟩
  have ho := hN.line.last.values.ot
  rw [hN'] at ho ⊢
  exact Marker.fixed _ (one_le_of_ne_z hu.positive.ne') ho

theorem ladder_of_pack {W : List Mat} (hp : Placed k (W.map label)) (ht : Trace k (pack k W))
    (hc : cof (arg (W.map label)) = .omega) (hw : Ordered W)
    (hl : arg (W.map label) ≤ ceiling) : Ladder k (pack k W) := by
  apply ladder_of_power ht hp.arg_small.1.ot hl hc (assembled_value hw k) _ (digit_children hw hc k)
  have hn : W ≠ [] := by rintro rfl;contradiction
  have hs := ht.line.last.std
  have ha := Groups.atomic (rfl : pack k W = Groups.chain k (W.map label))
    (by simp [hn]) hp.1 hs.1 hs.2
  have hu : 2 ≤ (pack k W).length := by
    rw [pack,Groups.chain,List.length_append,Groups.stem_length];unfold Markers.width;omega
  apply Peel.move ⟨_,hs⟩ ha.1
  exact fun he => (ha.2 ((pack k W).length-1) (by omega) (by omega)).ne' (e0_of_col he)

theorem ladder_strict (hx : isOT x = true) (hl : x < ceiling) (hc : cof x = .omega) (k : Nat) :
    Ladder k (encode k x) := by
  obtain ⟨hw,he⟩ := represent hx ((z_le _).lt_of_ne (by rintro rfl;contradiction)) hl
  obtain ⟨ht,hp⟩ := assembled hw k
  exact ladder_of_pack hp ht (by rw [he,hc]) hw (he.trans_le hl.le)

theorem ladder_top (k : Nat) : Ladder k (push k summit.1) ∧
    evaluate (push k summit.1) = F k (omega ceiling) := by
  have ht := top_trace.mono (Nat.zero_le k)
  have he := ht.value ht.lift.line.last.std
  rw [summit_tree.eval,show q ceiling = omega ceiling by decide] at he
  have hm : Third.Moves summit.1 := Peel.move summit (by decide) (by decide)
  refine ⟨ladder_of_power ht.lift summit_tree.data.2.2.ot le_rfl (by decide) he ?_ ?_,he⟩
  · exact (((hm.graft_step (P := [])).1.graft_step (P := [])).1.graft_step (P := chunk k)).1
  intro n
  rw [Third.push_step _ _ hm]
  exact (ht.child summit_tree (by decide) n).lift

theorem ladder (hx : isOT x = true) (hl : x ≤ ceiling) (hc : cof x = .omega) (k : Nat) :
    ∃ M, Ladder k M ∧ evaluate M = F k (omega x) := by
  rcases hl.eq_or_lt with rfl|hl
  · exact ⟨_,ladder_top k⟩
  exact ⟨_,ladder_strict hx hl hc k,(encode_data hx ((z_le _).lt_of_ne
    (by rintro rfl;contradiction)) hl k).2.1⟩

#print axioms ladder
end Fan
end Ytosk.Inverse.Locate

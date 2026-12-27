import Inverse.LocateAssemble

/-! # Inversion at every F k (omega x) for a positive exponent below the certified endpoint -/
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

def digit : T → Mat
  | psi _ b _ => (segment.run? (writeTerm (exponent b))).getD []
  | z => []

def digits (x : T) := (summands x).map digit
def encode (k : Nat) (x : T) := pack k (digits (sub x one))

theorem basic (hx : isOT x = true) (hl : x ≤ ceiling) :
    ∃ D : trio.State, D.1 = (segment.run? (writeTerm x)).getD [] ∧ segment.Inside D ∧ evaluate D.1 = x := by
  have hc : x < Om one := hl.trans_lt (val_lt_Om1 (Tower.val summit_tree))
  let a : exbOT.State := ⟨writeTerm x,(read_ot _).mp (by simpa using hx),
    (read_lt _ _).mp (by simpa using hc)⟩
  have he : readTerm a.1 = x := read_write x
  let b : segment.terms.State := ⟨a,(Fan.domain a).mpr (he.trans_le hl)⟩
  have hh : segment.run? (writeTerm x) = some (segment.convert b).1.1 := segment.run_spec b
  refine ⟨_,by rw [hh];rfl,(segment.convert b).2,?_⟩
  exact (val_unique (evaluate_val (segment.convert b).1.2.1 (segment.convert b).1.2.2)
    (segment.sound b)).trans he

theorem digit_spec (hs : Single x) (hl : x < ceiling) :
    standard (digit x) ∧ TRIO.seqlex (digit x) summit.1 ∧ omega (evaluate (digit x)) = x := by
  obtain ⟨ho,u,b,rfl⟩ := hs
  have hc := hl.trans (val_lt_Om1 (Tower.val summit_tree))
  have hu : u = z := lt_one_iff.mp ((lt_om_iff.mp hc).resolve_left (by simp))
  subst u
  obtain ⟨he,_,hv⟩ := Logarithm.inverse ho
  have ht : exponent b < ceiling := by
    rw [← omega_reflect he summit_tree.data.2.2.ot,hv,show omega ceiling = ceiling by decide]
    exact hl
  obtain ⟨D,hd,hi,hd'⟩ := basic he ht.le
  change D.1 = digit (psi z b z) at hd
  rw [← hd,hd']
  refine ⟨D.2,Peel.lex.mp ?_,hv⟩
  exact (BMRank.le hi).lt_of_ne (fun e => by
    have hh : D = summit := Common.injective e
    rw [hh,summit_tree.eval] at hd';exact ht.ne hd'.symm)

theorem expand_digits (hx : isOT x = true) (hl : x < ceiling) :
    Ordered (digits x) ∧ (digits x).map (fun M => omega (evaluate M)) = summands x := by
  obtain ⟨D,_,hi,hd⟩ := basic hx hl.le
  have hr := (summit_tree.path summit rfl hi).data.2.2
  rw [hd] at hr
  have all (t : T) (ht : t ∈ summands x) : t < ceiling := by
    cases x with
    | z => contradiction
    | psi a b c =>
      have hh := hr.dec
      rw [summands] at ht hh
      rcases List.mem_cons.mp ht with rfl|ht
      · exact (head_le_self _).trans_lt hl
      exact ((List.pairwise_cons.mp hh).1 _ ht).trans_lt ((head_le_self _).trans_lt hl)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro M hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    have hh := digit_spec (hr.single _ ht) (all _ ht)
    exact ⟨hh.1,hh.2.1⟩
  · rw [digits,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hr.dec
    intro s t hs ht hl' he
    obtain ⟨hs',hs'',hv⟩ := digit_spec (hr.single _ hs) (all _ hs)
    obtain ⟨ht',ht'',hu⟩ := digit_spec (hr.single _ ht) (all _ ht)
    let A : trio.State := ⟨digit s,hs'⟩
    let B : trio.State := ⟨digit t,ht'⟩
    have hA : segment.Inside A := (BMRank.rank_lt_iff.mp (Peel.lex.mpr hs'')).to_reflTransGen
    have hB : segment.Inside B := (BMRank.rank_lt_iff.mp (Peel.lex.mpr ht'')).to_reflTransGen
    have hh := segment.smaller hB (BMRank.rank_lt_iff.mp (show rank A < rank B from Peel.lex.mpr he))
      (evaluate_val ht'.1 ht'.2) (evaluate_val hs'.1 hs'.2)
    exact hl'.not_gt (hv.symm.trans_lt ((omega_lt_omega (segment.good _ hA).1
      (segment.good _ hB).1 hh).trans_eq hu))
  rw [digits,List.map_map]
  exact List.map_congr_left (g := id) (fun s hs => (digit_spec (hr.single _ hs) (all _ hs)).2.2)
    |>.trans (List.map_id _)


theorem sum_digits (hx : isOT x = true) (hn : z < x) :
    sumN (one :: summands (sub x one)) = x := by
  cases x with
  | z => exact (lt_irrefl _ hn).elim
  | psi a b c =>
    by_cases hh : one < psi a b z
    · have he : sub (psi a b c) one = psi a b c := by
        rw [show one = psi z z z by rfl,sub,if_pos (show lt (psi z z z) (psi a b z) = true from hh)]
      rw [he,summands,sumN_one_cons_gt (show Single (psi a b z) from
        ⟨isOT_head hx,a,b,rfl⟩) hh]
      exact Mountain.total hx
    have he := (le_of_not_gt hh).antisymm (one_le_of_ne_z (by simp))
    change psi a b z = psi z z z at he
    obtain ⟨rfl,rfl,_⟩ := psi.inj he
    have hs : sub (psi z z c) one = c := by
      rw [show one = psi z z z by rfl,sub,if_neg (by decide : ¬ lt (psi z z z) (psi z z z) = true)]
      cases c <;> rfl
    rw [hs]
    exact Mountain.total hx

theorem represent (hx : isOT x = true) (hn : z < x) (hl : x < ceiling) :
    Ordered (digits (sub x one)) ∧ arg ((digits (sub x one)).map label) = x := by
  have hs := isOT_sub_sfx hx one
  have hh := le_add_left_self hs one
  rw [add_sub_cancel' isOT_one hx (one_le_of_ne_z hn.ne')] at hh
  obtain ⟨h,he⟩ := expand_digits hs (hh.trans_lt hl)
  refine ⟨h,?_⟩
  unfold arg Groups.argument
  rw [List.map_map,List.map_map]
  change sumN (one :: (digits (sub x one)).map (fun M => omega (evaluate M))) = _
  rw [he];exact sum_digits hx hn

theorem encode_data (hx : isOT x = true) (hn : z < x) (hl : x < ceiling) (k : Nat) :
    Trace k (encode k x) ∧ evaluate (encode k x) = F k (omega x) ∧ Remaining.At (encode k x) := by
  obtain ⟨h,he⟩ := represent hx hn hl
  exact ⟨(assembled h k).1,by rw [encode,assembled_value h,treeTerm,he],assembled_bounds h k⟩

theorem encode_run (hx : isOT x = true) (hn : z < x) (hl : x < ceiling) (k : Nat) :
    run (writeTerm (F k (omega x))) (budget (encode k x).length) = some (encode k x) := by
  obtain ⟨ht,he,_⟩ := encode_data hx hn hl k
  rw [← he];exact ht.run

#print axioms encode_run
#print axioms encode_data
end Fan
end Ytosk.Inverse.Locate

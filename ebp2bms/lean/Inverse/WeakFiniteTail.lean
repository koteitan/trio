import Inverse.WeakPowers

/-! # Divisibility of the epsilon index forces a lower bound on the raw summands -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Googology Googology.Notation.ExBuchholz
open Epsilon (Points number number_rank)
open BMRank (rank Correct)
open Ordinal
open scoped Ordinal
variable {A B : trio.State} {X Y : Points}

open Powers (block put series)
open Witness (highM)
namespace Finite
variable {k m : Nat} {α β γ : Ordinal.{0}}

open Powers (part)

theorem norm_end (p : T) (k : Nat) : ∃ v, spArg z z (app p (part k)) = app v (part k) := by
  rw [spArg_app,Powers.part,spArg_cons,spArg,step]
  split
  · rename_i h
    have hh : head (natT k) < psi (succ one) z z :=
      (head_le_self _).trans_lt (natT_lt_om one k)
    have hl := split_fst_of_head_lt hh
    have hs := split_app (psi (succ one) z z) (natT k)
    rw [hl] at hs
    have he : (split (natT k) (psi (succ one) z z)).2 ≠ z := by
      intro he
      rw [he] at hs
      exact not_lt_z _ ((show spArg z z p < natT k from h.1).trans_eq (show z = natT k from hs).symm)
    refine ⟨z,?_⟩
    rw [H_eq (Powers.part_ot k),hl,if_neg he]
  generalize spArg z z p = t
  induction t with
  | z => exact ⟨z,rfl⟩
  | psi a b c _ _ ih =>
    rw [add_psi_psi]
    split
    · exact ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := ih
    exact ⟨psi a b v,congrArg (psi a b) hv⟩

def Bound (b : T) (k : Nat) : Prop := ∀ q ∈ summands b, part k ≤ q

theorem part_step (hl : part k < psi a y z) : part (k+1) ≤ psi a y z := by
  rcases psi_lt_psi_z_iff.mp hl with hlo|⟨rfl,hlo⟩
  · exact (psi_lt_psi_z_iff.mpr (.inl hlo)).le
  have h : natT (k+1) ≤ y := by rw [Powers.nat_succ];exact Ytosk.succ_le_of_lt hlo
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩)).le

theorem Bound.advance (hf : Form x) (h : Bound x k) (hne : ∀ p, x ≠ app p (part k)) :
    Bound x (k+1) := by
  induction x with
  | z => simp [Bound,summands]
  | psi a y c _ _ ih =>
    have hi := ih (cons_iff.mp hf).2.2.1 (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun p e => hne (psi a y p) (congrArg (psi a y) e))
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · cases c with
      | z => exact part_step ((h _ List.mem_cons_self).lt_of_ne (Ne.symm (hne z)))
      | psi d u t => exact (hi _ List.mem_cons_self).trans (cons_iff.mp hf).2.2.2.1
    exact hi _ hq

theorem nearby (hx : number X ≠ 0) (hd : unit (k+1) ∣ number X)
    (hl : α < rank X.1) :
    ∃ Y : Points, number Y ≠ 0 ∧ unit k ∣ number Y ∧
      α < rank Y.1 ∧ TransGen trio.Rel Y.1 X.1 := by
  obtain ⟨β,hb⟩ := hd
  rw [unit_succ,mul_assoc] at hb
  have hβ : Order.IsSuccLimit (ω * β) := limit_iff.mpr
    ⟨fun he => hx (by rw [hb,he,mul_zero]),β,rfl⟩
  have hd' : Order.IsSuccLimit (number X) := limit_iff.mpr ⟨hx,
    dvd_trans (show ω ∣ unit (k+1) by
      simpa only [opow_one] using (opow_dvd_opow ω
        (by simp : (1 : Ordinal.{0}) ≤ ((k+1 : Nat) : Ordinal.{0})))) ⟨β,by rw [unit_succ,mul_assoc];exact hb⟩⟩
  haveI : Small.{0} {a : Ordinal.{0} // a < number X} := Ordinal.small_Iio _
  rw [number_rank,Ord.eps_limit hd',Ordinal.lt_iSup_iff] at hl
  obtain ⟨⟨δ,hδ⟩,ht⟩ := hl
  rw [hb,lt_mul_iff_of_isSuccLimit hβ] at hδ
  obtain ⟨γ,hγ,hg⟩ := hδ
  have hu : Ord.eps (unit k * γ) < rank X.1 := by
    rw [number_rank,hb]; exact Ord.eps_strictMono (mul_lt_mul_of_pos_left hγ (unit_pos _))
  obtain ⟨A,ha,_⟩ := Common.realizes X.1 hu.le
  have hs : Fixed.Large A.1 := (Epsilon.iff_large A).mp (by
    unfold Epsilon.Fixed;rw [ha,Ord.opow_eps])
  let Y : Points := ⟨A,hs⟩
  have he : number Y = unit k * γ := Ord.eps_strictMono.injective ((number_rank Y).symm.trans ha)
  refine ⟨Y,(zero_le.trans_lt (hg.trans_eq he.symm)).ne',⟨γ,he⟩,?_,BMRank.rank_lt_iff.mp (ha.trans_lt hu)⟩
  exact (ht.trans (Ord.eps_strictMono hg)).trans_eq ha.symm

theorem large (s : Base X.1.1 b) (hx : number X ≠ 0) (hd : unit k ∣ number X) :
    Powers.Large X.1.1 k := by
  induction k generalizing X b with
  | zero => exact s.high
  | succ k ih =>
    have hd' : unit k ∣ number X :=
      dvd_trans (opow_dvd_opow _ (Nat.cast_le.mpr (Nat.le_succ k))) hd
    apply Bound.advance (raw_form _) (ih s hx hd')
    intro p hp
    obtain ⟨v,hv⟩ := norm_end p k
    have he : b = app v (part k) := by rw [← s.normal,hp,hv]
    subst b
    have ho := Logarithm.cut_ot s.tree.data.2.2.ot
    have ht : Certified X.1.1 := by unfold Certified;rw [s.tree.eval];exact s.tree
    have hc := BMRank.of_tree (A := X.1) ht
    have hr := hc.2.trans (congrArg BMRank.value s.tree.eval)
    have hl : BMRank.value (psi z v z) < rank X.1 := by
      rw [hr,BMRank.value_lt ho s.tree.data.2.2.ot]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [part])⟩)
    obtain ⟨Y,hy,hd'',hl',hu⟩ := nearby hx hd hl
    have hy' := ht.path X.1 rfl hu.to_reflTransGen
    obtain ⟨c,sc⟩ := base Y.2.atomic Y.2.free hy'
    have hc' := (BMRank.of_tree (A := Y.1) hy').2.trans (congrArg BMRank.value sc.tree.eval)
    have hlt := BMRank.lt hu
    rw [hc',BMRank.value_lt ho sc.tree.data.2.2.ot] at hl'
    rw [hc',hr,BMRank.value_lt sc.tree.data.2.2.ot s.tree.data.2.2.ot] at hlt
    have hv' := ((psi_lt_psi_z_iff.mp hl').resolve_left (lt_irrefl _)).2
    have hu' := ((psi_lt_psi_z_iff.mp hlt).resolve_left (lt_irrefl _)).2
    obtain ⟨t,rfl,ht',_⟩ := between_app (by rwa [app_z_right] : app v z < c) hu'.le
    have hm := (app_lt_app_left_iff _).mp hu'
    cases t with
    | z => exact lt_irrefl _ ht'
    | psi a y c =>
      have hh : part k ≤ psi a y z := sc.ge (ih sc hy hd'') _
        (by rw [summands_app];exact List.mem_append_right _ List.mem_cons_self)
      exact hh.not_gt ((head_le_self _).trans_lt hm)


theorem zeros_tree (k : Nat) : Tree (Witness.zeros k).1 (natT k) := by
  have hs : Std2 Witness.lowM.1 := .exp 2 (.diag 1)
  have ht : Tree (Witness.zeros k).1 _ := Tree.two (.exp k hs)
  have he := val_unique (Tower.val ht) (Witness.zeros_val k)
  rw [Witness.read_num] at he
  rw [← he];exact ht

theorem put_tree (s : Base X.1.1 b) (hx : number X ≠ 0) (hd : unit k ∣ number X)
    (hs : standard (put X.1.1 k)) : Tree (put X.1.1 k) (Powers.val b k) := by
  have hb : one ≤ b := le_of_not_gt fun h => by
    have hh := X.2.pos s.tree
    rw [lt_one_iff.mp h] at hh
    exact lt_irrefl _ hh
  have ht : wT ≤ psi z b z := by
    rcases hb.eq_or_lt with rfl|h
    · exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩)).le
  have he : Low.put X.1.1 (Witness.zeros k).1 = put X.1.1 k := by
    rw [Low.form,Witness.zeros_eq,Low.block,TRIO.shiftr01,List.map_replicate]
    rfl
  rw [← he] at hs ⊢
  exact Insert.build (zeros_tree k) s (large s hx hd)
    (Low.Below.of_le ((Deep.nat_lt k).le.trans ht)) hs

theorem put_certified (ht : Certified X.1.1) (hx : number X ≠ 0) (hd : unit k ∣ number X)
    (hs : standard (put X.1.1 k)) : Certified (put X.1.1 k) := by
  obtain ⟨b,s⟩ := base X.2.atomic X.2.free ht
  have h := put_tree s hx hd hs
  unfold Certified;rw [h.eval];exact h

#print axioms large
#print axioms put_tree
end Finite
end Ytosk.Inverse.Weak

import Inverse.GroveCap
import Inverse.Construction

/-! # Assembling a nonincreasing row below the diagonal -/
namespace Ytosk.Inverse.Grove.Diagonal
open T Forest Graft
open Groups (liftBy Sound)
open Mountain (box upper Cargo weight row)
open Stack (Tree Roots)
open Principal (standard)
open Weak.Upper (threshold)
open AfterPeak (term matrix)
open BMRank (rank)
variable {M P : Mat} {n : Nat} {A B D E : trio.State} {S : Cargo} {x : T}

def Capacity (P : Mat) (D : trio.State) :=
  ∀ n, standard (P ++ row 1 0 (List.replicate n (D.1,z)))

theorem lower (hs : standard (P ++ box 1 0 B.1)) (hl : rank A ≤ rank B) :
    standard (P ++ box 1 0 A.1) := by
  have he (M : Mat) : P ++ box 1 0 M = P ++ [(1,1,1)] ++ liftBy 2 M := by
    rw [List.append_assoc];rfl
  rw [he] at hs ⊢
  exact Woods.down 2 (by decide) _ hs hl

theorem capacity (hs : standard (P ++ box 1 0 B.1)) (hl : rank A < rank B)
    (ht : Tree A.1 x) : Capacity P A := by
  obtain ⟨E,he,hr⟩ := Groups.next_spec A
  have hu := lower (A:=E) hs (hr.symm ▸ Order.succ_le_of_lt hl)
  have hx : P ++ box 1 0 E.1 = P ++ box 1 0 A.1 ++ [(2,0,0)] := by
    rw [he];simp [box,Groups.lift_shift,TRIO.shiftr01]
  rw [hx] at hu
  intro n
  have hf := (Badge.ground ht 2).shape
  rw [show List.replicate n (A.1,z) = Mountain.repeated A.1 z n from rfl,
    Mountain.repeated_row]
  have hh : standard (expand (P ++ box 1 0 A.1 ++ [(2,0,0)]) n) :=
    ⟨.exp _ hu.1,expand_ne_SRO hu.1 _⟩
  rw [box,Mountain.repeat_tag (r:=0) P (fun hi => hf.lower hi)] at hh
  exact hh

theorem start (hl : rank D < rank roof) (ht : Tree D.1 x) :
    Capacity Fan.summit.1 D := by
  rw [BMRank.eqn roof (by decide),Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  let j := i+1
  have hj : rank D < rank (trio.step roof j) := (Order.lt_succ_iff.mp hi).trans_lt
    (Groups.strict_steps (N:=roof) (by decide) (by decide) i)
  have hu : standard (High.roof.1 ++ liftBy 2 (trio.step roof j).1) := by
    rw [show High.roof.1 ++ liftBy 2 (trio.step roof j).1 = (trio.step roof (j+1)).1 from
      (Pier.cap_step parent roof.2 j).symm]
    exact (trio.step roof _).2
  have hh : standard (Fan.summit.1 ++ box 1 0 (trio.step roof j).1) := hu
  exact capacity hh hj ht

theorem Capacity.assemble (h : Capacity P A) (hb : Groups.Bounded S A) (hs : Sound S) :
    standard (P ++ row 1 0 S) := by
  induction S generalizing P A with
  | nil => exact h 0
  | cons p S ih =>
    obtain ⟨M,x⟩ := p
    obtain ⟨B,hB,hl⟩ := hb.1 (M,x) List.mem_cons_self
    change B.1 = M at hB
    subst M
    have hh := List.pairwise_cons.mp hb.2
    have hm : Groups.Bounded S B := by
      refine ⟨?_,hh.2⟩
      intro p hp
      obtain ⟨D,hD,_⟩ := hb.1 p (List.mem_cons_of_mem _ hp)
      refine ⟨D,hD,le_of_not_gt ?_⟩
      rw [Peel.lex,hD];exact hh.1 p hp
    have hx : Capacity P B := by
      rcases hl.eq_or_lt with e|e
      · rwa [Common.injective e]
      apply capacity (B:=A) (x:=x) _ e (hs _ List.mem_cons_self)
      simpa [row] using h 1
    rw [Mountain.row_cons,← List.append_assoc]
    apply ih _ hm (fun p hp => hs _ (List.mem_cons_of_mem _ hp))
    intro n
    have hh' := hx (n+1)
    rw [List.replicate_succ,Mountain.row_cons,← List.append_assoc] at hh'
    exact hh'

def Sorted (S : Cargo) := S.Pairwise (fun p q => q.2 ≤ p.2)

theorem weight_bound (hs : Sound S) : head (weight S) ≤ threshold := by
  cases S with
  | nil => exact z_le _
  | cons p S =>
    obtain ⟨M,x⟩ := p
    have ht : Tree M x := hs _ List.mem_cons_self
    exact (Nested.upper_mono ((val_lt_Om1 (Tower.val ht)).trans
      (by decide : Om one < app Lift.W one))).le

theorem weight_ot (hs : Sound S) (h : Sorted S) : isOT (weight S) = true := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    obtain ⟨M,x⟩ := p
    obtain ⟨hl,hh⟩ := List.pairwise_cons.mp h
    have ht : Tree M x := hs _ List.mem_cons_self
    refine isOT_app_of (Mountain.upper_ot ht)
      (ih (fun p hp => hs _ (List.mem_cons_of_mem _ hp)) hh) ?_
    intro q hq
    rw [List.mem_singleton.mp hq]
    cases S with
    | nil => exact z_le _
    | cons p S => exact Nested.upper_mono.monotone (hl p List.mem_cons_self)

theorem inside_iter (ht : Tree M x) (hl : x < ceiling) : ∃ n, x < iter n := by
  let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
  have hh := (Woods.tree_lt (D:=D) (E:=roof) ht roof_tree).mpr hl
  rw [BMRank.eqn roof (by decide),Ordinal.lt_iSup_iff] at hh
  obtain ⟨n,hn⟩ := hh
  exact ⟨n,(Woods.tree_lt (D:=D) (E:=trio.step roof (n+1)) ht (iter_tree n)).mp
    ((Order.lt_succ_iff.mp hn).trans_lt (Groups.strict_steps (N:=roof) (by decide) (by decide) n))⟩

theorem below_arg {v : T} (hx : isOT x = true) (hl : x < psi z v z) :
    ∀ q ∈ comps z x, q < v := by
  cases x with
  | z => simp [comps]
  | psi a b c =>
    obtain ⟨rfl,hh⟩ := (psi_lt_psi_z_iff.mp hl).resolve_left (not_lt_z _)
    exact fun q hq => (comps_tail_le hx (b:=b) le_rfl q hq).trans_lt hh

theorem inside_comps (ht : Tree M x) (hl : x < ceiling) :
    ∀ q ∈ comps z x, q < app threshold (upper x) := by
  obtain ⟨n,hn⟩ := inside_iter ht hl
  induction n with
  | zero =>
    intro q hq
    have hh : q < app threshold Lift.W := below_arg ht.data.2.2.ot hn _ hq
    rcases (Mountain.upper_ge x).eq_or_lt with he|he
    · rwa [← he]
    exact hh.trans ((app_lt_app_left_iff _).mpr he)
  | succ n ih =>
    rcases lt_or_ge x (iter n) with he|he
    · exact ih he
    rw [next] at hn
    intro q hq
    have hh := below_arg ht.data.2.2.ot hn _ hq
    rcases (Nested.upper_mono.monotone he).eq_or_lt with hv|hv
    · rwa [← hv]
    exact hh.trans ((app_lt_app_left_iff _).mpr hv)

def Below (S : Cargo) := ∀ p ∈ S, p.2 < ceiling

theorem comps_bound (hs : Sound S) (hl : Below S) (h : Sorted S) :
    ∀ q ∈ comps z (weight S), q < app threshold (weight S) := by
  cases S with
  | nil => simp [weight,comps]
  | cons p S =>
    obtain ⟨M,x⟩ := p
    obtain ⟨hh,_⟩ := List.pairwise_cons.mp h
    have ht : Tree M x := hs _ List.mem_cons_self
    intro q hq
    rw [weight,← app_assoc]
    apply lt_of_lt_of_le _ (le_app_self _ _)
    have ha : ∀ U : Cargo, Sound U → Below U → (∀ p ∈ U, p.2 ≤ x) →
        q ∈ comps z (weight U) → q < app threshold (upper x) := by
      intro U
      induction U with
      | nil => simp [weight,comps]
      | cons p U ih =>
        obtain ⟨M,y⟩ := p
        intro hu hv hw hq
        rw [weight,comps_app] at hq
        rcases List.mem_append.mp hq with hq|hq
        · have hy : Tree M y := hu _ List.mem_cons_self
          have he : y ≤ x := hw _ List.mem_cons_self
          rw [upper,comps,if_neg (by decide)] at hq
          simp only [comps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|hq|hq
          · exact ((val_lt_Om1 (Tower.val hy)).trans (by decide : Om one < threshold)).trans_le
              (le_app_self _ _)
          · have hb := inside_comps hy (hv _ List.mem_cons_self) q hq
            rcases (Nested.upper_mono.monotone he).eq_or_lt with e|e
            · rwa [← e]
            exact hb.trans ((app_lt_app_left_iff _).mpr e)
          exact ((comps_tail_le (by decide : isOT wT = true) (b:=one) le_rfl q hq).trans_lt
            (by decide : one < threshold)).trans_le (le_app_self _ _)
        exact ih (fun p hp => hu _ (List.mem_cons_of_mem _ hp))
          (fun p hp => hv _ (List.mem_cons_of_mem _ hp))
          (fun p hp => hw _ (List.mem_cons_of_mem _ hp)) hq
    exact ha _ hs hl (by intro p hp;rcases List.mem_cons.mp hp with rfl|hp;exact le_rfl;exact hh p hp) hq

theorem term_ot (hs : Sound S) (hl : Below S) (h : Sorted S) : isOT (term S) = true := by
  have ho : isOT (app threshold (weight S)) = true :=
    isOT_app_of (by decide) (weight_ot hs h) (fun q hq => by
      rw [List.mem_singleton.mp hq];exact weight_bound hs)
  refine isOT_psi_iff.mpr ⟨rfl,ho,rfl,z_le _,?_⟩
  intro q hq
  rw [AfterPeak.arg,comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt Weak.fan_base.tree.data.2.2.ot q hq).trans_le (le_app_self _ _)
  exact comps_bound hs hl h q hq

theorem order (hs : Sound S) (h : Sorted S) :
    S.Pairwise (fun p q => ¬ TRIO.seqlex p.1 q.1) := by
  induction S with
  | nil => exact .nil
  | cons p S ih =>
    obtain ⟨hl,hh⟩ := List.pairwise_cons.mp h
    refine .cons ?_ (ih (fun p hp => hs _ (List.mem_cons_of_mem _ hp)) hh)
    intro q hq he
    have hp := hs p List.mem_cons_self
    have ht := hs q (List.mem_cons_of_mem _ hq)
    exact (hl q hq).not_gt ((Woods.tree_lt (D:=⟨_,hp.data.1,hp.data.2.1⟩)
      (E:=⟨_,ht.data.1,ht.data.2.1⟩) hp ht).mp (Peel.lex.mpr he))

theorem standard_row (hs : Sound S) (hl : Below S) (h : Sorted S) : standard (matrix S) := by
  cases S with
  | nil => exact Fan.summit.2
  | cons p S =>
    have ht := hs p List.mem_cons_self
    let A : trio.State := ⟨p.1,ht.data.1,ht.data.2.1⟩
    have hh := (Woods.tree_lt (D:=A) (E:=roof) ht roof_tree).mpr (hl p List.mem_cons_self)
    have ho := order hs h
    apply (start hh ht).assemble _ hs
    refine ⟨?_,ho⟩
    intro q hq
    have hu := hs q hq
    refine ⟨⟨_,hu.data.1,hu.data.2.1⟩,rfl,le_of_not_gt ?_⟩
    rw [Peel.lex]
    rcases List.mem_cons.mp hq with rfl|hq
    · exact seqlex_irrefl _
    exact (List.pairwise_cons.mp ho).1 q hq

theorem assembled (hs : Sound S) (hl : Below S) (h : Sorted S) :
    Tree (matrix S) (term S) :=
  AfterPeak.tree hs (term_ot hs hl h) (standard_row hs hl h)

theorem assembled_lt (hs : Sound S) (hl : Below S) (h : Sorted S) :
    term S < ceiling :=
  (Woods.tree_lt (D:=⟨_,standard_row hs hl h⟩) (E:=roof)
    (assembled hs hl h) roof_tree).mp (rows_below S hs _)

theorem assembled_run (hs : Sound S) (hl : Below S) (h : Sorted S) :
    Locate.run (writeTerm (term S)) (Locate.budget (matrix S).length) = some (matrix S) :=
  row_run S hs (term_ot hs hl h) (standard_row hs hl h)

#print axioms assembled
#print axioms assembled_lt
#print axioms assembled_run
end Ytosk.Inverse.Grove.Diagonal


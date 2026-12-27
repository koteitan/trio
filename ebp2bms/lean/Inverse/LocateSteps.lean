import Inverse.LocateExponents

/-! # Shape of the actual googology-lean fundamental sequences under F -/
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

theorem read_add (X Y : Term) : readTerm (X.addT Y) = app (readTerm X) (readTerm Y) := by
  induction X with
  | nil => rfl
  | cons a b c _ _ ih => rw [Term.addT_cons,readTerm,readTerm,app,ih]

theorem dom_one (X : Term) (h : X.OT) (hd : X.dom = Term.t1) :
    ∃ t, readTerm X = app t one :=
  ⟨_,(congrArg readTerm (Term.eq_addT_one_of_dom_eq_one X h hd)).symm.trans (read_add _ _)⟩

theorem dom_limit (hx : isOT x = true) (hl : x < Om one) (hc : cof x = .omega) :
    (writeTerm x).dom = Term.tw := by
  have ho := (read_ot _).mp (show isOT (readTerm (writeTerm x)) = true by simpa using hx)
  have hn : writeTerm x ≠ .nil := by cases x <;> first | contradiction | simp [writeTerm]
  have hh : writeTerm x < Term.tW := (read_lt _ _).mp (by simpa using hl)
  rcases Term.dom_eq_one_or_tw _ ho hh hn with hd|hd
  · obtain ⟨t,he⟩ := dom_one _ ho hd
    rw [read_write] at he
    rw [he,cof_app _ (show one ≠ z by decide)] at hc;contradiction
  exact hd

theorem dom_tw (hd : (writeTerm x).dom = Term.tw) (i : Nat) (X : Term) :
    (writeTerm (tw x i)).dom = Term.tw ∧
    readTerm ((writeTerm (tw x i)).fs X) = tw (readTerm ((writeTerm x).fs X)) i := by
  induction i with
  | zero => exact ⟨hd,rfl⟩
  | succ i ih =>
    have h1 : (writeTerm (tw x i)).dom ≠ .nil := by rw [ih.1];decide
    have h2 : (writeTerm (tw x i)).dom ≠ Term.t1 := by rw [ih.1];decide
    rw [tw,writeTerm,writeTerm,Term.dom_psi_nil_of_lim h1 h2,Term.fs_psi_nil_of_lim h1 h2]
    exact ⟨ih.1,by rw [Term.psi,readTerm,ih.2];rfl⟩

theorem step_outer (hd : (writeTerm x).dom = Term.tw) (k : Nat) (X : Term) :
    readTerm ((writeTerm (F k x)).fs X) = F k (readTerm ((writeTerm x).fs X)) := by
  have hh := dom_tw hd (k+1) X
  rw [Markers.F,writeTerm,writeTerm,Term.fs_psi_of_tw hh.1,Term.psi,readTerm,hh.2];rfl

theorem principal_step (X Y : Term) (hn : X.dom ≠ .nil) (hs : X.dom ≠ Term.t1) :
    ∃ t, readTerm (Term.fs (.cons .nil X .nil) Y) = psi z t z := by
  rw [Term.fs,if_neg hn,if_neg hs]
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  split
  · split
    · split <;> exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem exponent_limit {t : T} (hx : isOT x = true) (hc : cof x = .omega)
    (he : omega x = psi z t z) : (writeTerm t).dom ≠ Term.t1 := by
  intro hd
  have ho := isOT_omega hx
  rw [he] at ho
  obtain ⟨y,hy⟩ := dom_one _ ((read_ot _).mp (by simpa using isOT_arg ho)) hd
  rw [read_write] at hy
  subst t
  have hs := Logarithm.cut_ot ho
  obtain ⟨hh,_,hv⟩ := Logarithm.inverse hs
  obtain ⟨s,b,hb,hb'⟩ := omega_succ_form hh
  rw [hv] at hb
  obtain ⟨rfl,rfl,_⟩ := psi.inj hb
  have ht := (Logarithm.unique hx he).symm.trans (Logarithm.unique (isOT_succ hh) hb')
  rw [ht,succ,cof_app _ (show one ≠ z by decide)] at hc;contradiction

theorem step_shape (hx : isOT x = true) (hl : x ≤ ceiling) (hc : cof x = .omega)
    (he : readTerm a.1 = F k (omega x)) (n : Nat) :
    ∃ y, readTerm (exbOT.step a n).1 = F k (psi z y z) := by
  have ht : Small 0 x := ⟨hx,hl.trans_lt (summit_tree.eval.symm.trans_lt top_trace.line.bound)⟩
  have hp : z < x := (z_le _).lt_of_ne (by rintro rfl;contradiction)
  have hd := dom_limit ht.power.ot (countable ht.power.bound) (ht.limit hp)
  have ha : a.1 = writeTerm (F k (omega x)) := read_inj (by rwa [read_write])
  change ∃ y, readTerm (Term.fs a.1 (Term.idx a.1 n)) = _
  rw [ha,step_outer hd]
  obtain ⟨b,hb⟩ := ht.shape
  have hn : (writeTerm b).dom ≠ .nil := by
    intro hz
    have hh := (ht.outer hp).pos
    rw [hb,← read_write b,Term.dom_eq_nil_iff.mp hz] at hh
    exact lt_irrefl _ hh
  obtain ⟨y,hy⟩ := principal_step _ (Term.idx (writeTerm (F k (omega x))) n) hn (exponent_limit hx hc hb)
  refine ⟨y,congrArg (F k) ?_⟩
  rw [hb] at hy ⊢
  exact hy


theorem unwrap (h : isOT (tw x i) = true) : isOT x = true := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [tw] at h
    exact ih (isOT_psi_iff.mp h).1

theorem one_hit (he : readTerm a.1 = F k one) : ∃ D, Hit a D := by
  cases k with
  | zero =>
    apply total_below;rw [he];decide
  | succ k =>
    have he' : a = Common.marker k := Subtype.ext (read_inj (by
      rw [he,Common.marker,read_write];rfl))
    rw [he'];exact ⟨_,marker _⟩

theorem power_hit (hx : isOT x = true) (hl : x < ceiling) (he : readTerm a.1 = F k (omega x)) :
    ∃ D, Hit a D := by
  rcases (z_le x).eq_or_lt with rfl|hn
  · exact one_hit he
  obtain ⟨ht,hh,_⟩ := encode_data hx hn hl k
  refine ⟨⟨_,ht.line.last.std⟩,?_⟩
  unfold Hit;rw [he,← hh];exact ht.found

theorem step_power (hx : isOT x = true) (hl : x ≤ ceiling) (hc : cof x = .omega)
    (he : readTerm a.1 = F k (omega x)) (n : Nat) :
    ∃ y, isOT y = true ∧ y < x ∧ readTerm (exbOT.step a n).1 = F k (omega y) := by
  obtain ⟨y,hy⟩ := step_shape hx hl hc he n
  have hn : a.1 ≠ .nil := by intro h;rw [h] at he;contradiction
  have hu := (source_reach _ _).mp (.single (show exbOT.Rel (exbOT.step a n) a from ⟨hn,n,rfl⟩))
  rw [he,hy] at hu
  have hy' := (read_ot _).mpr (exbOT.step a n).2.1
  rw [hy,Markers.F] at hy'
  obtain ⟨ho,_,hv⟩ := Logarithm.inverse (unwrap (isOT_arg hy'))
  have hb : exponent y < x := by
    rw [← omega_reflect ho hx,hv]
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h] at hu;exact lt_irrefl _ hu
    exact hu.not_gt (Markers.F_lt k h)
  exact ⟨_,ho,hb,hy.trans (congrArg (F k) hv.symm)⟩

theorem step_hit (hx : isOT x = true) (hl : x < ceiling) (hc : cof x = .omega)
    (he : readTerm a.1 = F k (omega x)) (n : Nat) : ∃ E, Hit (exbOT.step a n) E := by
  obtain ⟨_,ho,hb,hy⟩ := step_power hx hl.le hc he n
  exact power_hit ho (hb.trans hl) hy

theorem digit_children {W : List Mat} (hw : Ordered W) (hc : cof (arg (W.map label)) = .omega)
    (k n : Nat) : Trace k (expand (pack k W) n) := by
  have hp := assembled hw k
  cases W using List.reverseRecOn with
  | nil => contradiction
  | append_singleton W M =>
    rw [List.map_append,List.map_singleton] at hc
    have hh := hp.2
    rw [List.map_append,List.map_singleton] at hh
    have hv : Placed k (W.map label) := ⟨fun _ h => hh.1 _ (List.mem_append_left _ h),
      fun _ h => hh.2 _ (List.mem_append_left _ h)⟩
    have ht : Tree M (evaluate M) := hh.1 (label M) (by simp)
    have hx : Small k (evaluate M) := ⟨ht.data.2.2.ot,hh.2 (label M) (by simp)⟩
    have hn : M ≠ [] := by
      rintro rfl
      change cof (Groups.argument ((W.map label ++ [label []]).map Prod.snd)) = .omega at hc
      rw [List.map_append,List.map_singleton,show (label []).2 = evaluate [] from rfl,Groups.argument_snoc hv.arg_small.1.ot hx.ot] at hc
      change cof (add (arg _) one) = .omega at hc
      rw [add_one_eq_succ hv.arg_small.1.ot,succ,cof_app _ (by decide : one ≠ z)] at hc
      contradiction
    have hg := hp.1
    rw [Groups.pack_snoc] at hg ⊢
    exact Trace.piece_children hg hv ht hx hn n

theorem output_step (hx : isOT x = true) (hl : x < ceiling) (hc : cof x = .omega)
    (he : readTerm a.1 = F k (omega x)) (hh : Hit a D) (hr : trio.Rel E D) : ∃ b, Hit b E := by
  have hn : z < x := (z_le _).lt_of_ne (by rintro rfl;contradiction)
  obtain ⟨ht,hv,_⟩ := encode_data hx hn hl k
  have hd : D.1 = encode k x := Found.unique hh (by rw [he,← hv];exact ht.found)
  obtain ⟨hw,ha⟩ := represent hx hn hl
  rcases hr with ⟨_,n,rfl⟩
  apply roundTrip_iff.mp
  change roundTrip (expand D.1 n) = true
  rw [hd]
  exact (digit_children hw (by rw [ha,hc]) k n).round

#print axioms step_shape
#print axioms step_hit
#print axioms output_step
end Fan
end Ytosk.Inverse.Locate

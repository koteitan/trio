import Inverse.InlayClose

/-! # A diagonal with the previous endpoint in the argument of psi_omega -/
namespace Ytosk.Inverse.Inlay.Sub
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
variable {P : Mat} {b : T}

namespace Front
variable (f : Front)

theorem located (ha : Atomic P) : Badge.Located (P ++ f.fixed) 2 := by
  have hl : Badge.Located P 1 := fun hi he => ⟨_,Seat.start hi ha he⟩
  intro N hi he
  exact hl.child (r:=0) f.floor hi he

def limit (P : Mat) := cap (P ++ f.fixed) 2

theorem diagonal {A L : Mat} {d : Nat} {y : T}
    (s : After.Base P b) (hn : y ≠ z) (hc : cof y = .big z)
    (hl : Deep.Reading 2 L y)
    (he : cap A d = P ++ (f.fixed ++ L)) (hloc : Badge.Located A d)
    (hs : standard (cap A d)) (ho : isOT (f.val b y) = true)
    (fill : ∀ {M : Mat} {x : T}, Tree M x → standard (A ++ liftBy d M) →
      isOT (f.val b (fs y x)) = true →
      After.Closed P (A ++ liftBy d M) (f.arg b (fs y x))) :
    After.Closed P (cap A d) (f.arg b y) := by
  have hn' : f.term y ≠ z := fun e => hn (app_eq_z e).2
  have hc' : cof (f.term y) = .big z := by rw [term,cof_app _ hn,hc]
  have hh := not_succ_of_cof_big hc'
  have hne : f.arg b y ≠ z :=
    fun h => (show Low.part (f.term y) ≠ z by simp [Low.part]) (app_eq_z h).2
  have hbig : cof (f.arg b y) = .big z := by
    rw [arg,cof_app _ (by simp [Low.part] : Low.part (f.term y) ≠ z),
      Low.part,cof,if_neg hn',if_neg (by rw [hh];decide),hc'];rfl
  have hfs (x : T) : fs (f.arg b y) x = f.arg b (fs y x) := by
    rw [arg,fs_app _ (by simp [Low.part] : Low.part (f.term y) ≠ z),Low.part,
      fs,if_neg hn',if_neg (by rw [hh];decide),hc']
    simp only [show lt z one = true from rfl,if_true]
    rw [term,fs_app _ hn];rfl
  have hcof : cof (f.val b y) = .omega := by
    change cof (psi z (f.arg b y) z) = _
    rw [cof,if_neg hne,if_neg (by rw [not_succ_of_cof_big hbig];decide),hbig];rfl
  let t := gam z (f.arg b y)
  have seq (n : Nat) : fs (f.val b y) (natT n) = t (n+1) :=
    fs_psi_diag hne hbig (by decide) n
  have kids (n : Nat) :
      Tree (expand (cap A d) n) (t n) ∧ Low.Range P (expand (cap A d) n) := by
    induction n with
    | zero =>
      rw [Badge.Located.expand_cap hloc hs]
      exact ⟨Tree.two (Interval.high_step 0),fun D h _ hd =>
        (hd (TRIO.seqlex_nil_iff.mpr h.1.1)).elim⟩
    | succ n ih =>
      have ht : standard (expand (cap A d) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
      have hv := (Normal.omega_ot ho hcof n).1
      have hx : t (n+1) = f.val b (fs y (t n)) := by unfold t;rw [gam,hfs];rfl
      rw [seq,hx] at hv
      rw [Badge.Located.cap_step hloc hs] at ht ⊢
      rw [hx]
      have hu := fill ih.1 ht hv
      exact ⟨hu.seed.tree,hu.range⟩
  have hr := f.reading hl (isOT_app_right (isOT_arg ho))
  have ha : Atomic (cap A d) := by rw [he]; exact hr.shape.atomic s.seed.atomic
  have hd : Snoc.arg (cap A d) = f.arg b y ∧ Roots (cap A d) (f.val b y) := by
    rw [he] at hs ⊢
    exact hr.roots s.seed s.eq (by simp) hs ho
  have ht : Tree (cap A d) (f.val b y) := by
    refine .node t hs.1 hs.2 hd.2 (fun n _ => (kids n).1) ?_ ?_
    · rintro (_|n) _
      · exact z_lt_psi _ _ _
      rw [← seq]
      exact (Normal.omega_ot ho hcof n).2
    intro u hu h
    obtain ⟨n,h'⟩ := fs_cof_omega _ ho hcof _ hu h
    rw [seq] at h'
    exact ⟨n+1,h'.le⟩
  have hv : Graft.Seed (cap A d) (f.arg b y) := by
    refine ⟨ha,ht,by rw [hd.1]; exact isOT_arg ho,?_⟩
    rw [hd.1,arg,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact s.seed.large _ hq
    rw [List.mem_singleton.mp hq]; exact Low.part_le _
  exact ⟨⟨hv,hd.1⟩,Low.Range.step hs ha.1 (Low.Range.seed hv) fun n => (kids n).2⟩

theorem shape (P : Mat) : f.limit P = P ++ (1,1,0)::(f.tailM ++ [(2,1,0)]) := by
  rw [limit,cap,List.append_assoc];rfl

theorem last : Deep.Reading 2 [(2,1,0)] (Om one) :=
  Deep.plain_cons (March.empty 3) (March.empty 2) (r:=0) (c:=z) (by decide) (by decide)

theorem full (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hs : standard (f.limit P)) (ho : isOT (f.val b (Om one)) = true) :
    After.Closed P (f.limit P) (f.arg b (Om one)) := by
  refine f.diagonal (A:=P++f.fixed) (d:=2) s (by decide) (by decide) last
    (f.shape P) (f.located s.seed.atomic) hs ho ?_
  intro M x ht hst hot
  rw [← form] at hst ⊢
  exact f.close (D:=⟨_,hst⟩) s hb ht rfl hot

#print axioms full

/-- The same extension problem is available again after one more 210. -/
def next : Front where
  tailM := f.tailM ++ [(2,1,0)]
  stop := f.term (Om one)
  floor := Canopy.floor_app f.floor last.shape.lower
  reading := by
    intro L x h hx
    rw [term,app_assoc] at hx ⊢
    rw [List.append_assoc]
    have h' : Deep.Reading 2 ((2,1,0)::L) (app (Om one) x) :=
      Deep.plain_cons (March.empty 3) h (r:=0) (c:=z) (by decide) (isOT_app_right (isOT_arg hx))
    exact f.reading h' hx
  base := by
    intro P b s hb hs ho
    rw [← f.shape] at hs ⊢
    exact f.full s hb hs ho

end Front
end Ytosk.Inverse.Inlay.Sub


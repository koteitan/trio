import Inverse.InlayLimit

/-! # Adding any certified countable argument below a 210 column -/
namespace Ytosk.Inverse.Inlay.Sub.Front
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Normal (many omega_ot)
open BMRank (rank)
variable {P M : Mat} {b x : T}

def Supports (L : Mat) (u : T) :=
  ∀ {P : Mat} {b : T}, After.Base P b → Inlay.arg ≤ b → standard (P ++ L) →
    isOT (Low.val b u) = true → After.Closed P (P ++ L) (app b (Low.part u))

/-- An already certified initial part of the argument under 210. -/
structure Stem where
  left : Mat
  value : T
  word : Levels.Full 3 left value
  read : ∀ {L : Mat} {y : T}, Deep.Reading 3 L y → isOT (app value y) = true →
    Deep.Reading 3 (left ++ L) (app value y)
  base : ∀ f : Front, Supports (f.fixed ++ (2,1,0)::left) (f.term (Low.part value))

def bare : Stem where
  left := []
  value := z
  word := .nil
  read := by intro L y h _;exact h
  base := by
    intro f P b s hb hs ho
    exact f.next.base s hb hs ho

variable (v : Stem)

def branch (M : Mat) : Mat := (2,1,0)::(v.left ++ liftBy 3 M)
def item (x : T) := Low.part (app v.value x)

def Adds (M : Mat) (x : T) :=
  ∀ f : Front, Supports (f.fixed ++ branch v M) (f.term (item v x))

theorem cons_read {L : Mat} {y : T} (ht : Tree M x) (h : Deep.Reading 2 L y)
    (ho : isOT (app (item v x) y) = true) :
    Deep.Reading 2 (branch v M ++ L) (app (item v x) y) := by
  have hx := isOT_app_left ho
  exact Deep.plain_cons (v.read (Deep.ground ht 3) (isOT_arg hx)) h (r:=0)
    (c:=app v.value x) (sf_ot hx) ho

def attach (f : Front) (ht : Tree M x) (ha : Adds v M x) : Front where
  tailM := f.tailM ++ branch v M
  stop := f.term (item v x)
  floor := by
    have hw := ((v.word.join (Word.ground ht)).single 0)
    intro i hi
    exact Canopy.floor_app f.floor (Badge.layout hw).lower hi
  reading := by
    intro L y h ho
    rw [term,app_assoc] at ho ⊢
    rw [List.append_assoc]
    exact f.reading (cons_read v ht h (isOT_app_right (isOT_arg ho))) ho
  base := ha f

theorem copies (ht : Tree M x) (ha : Adds v M x) (f : Front) (n : Nat) :
    Supports (f.fixed ++ many (branch v M) n) (f.term (mulT (item v x) n)) := by
  suffices ∃ g : Front, g.fixed = f.fixed ++ many (branch v M) n ∧
      g.stop = f.term (mulT (item v x) n) by
    obtain ⟨g,hm,he⟩ := this
    rw [← hm,← he]
    exact fun {_ _} s hb hs ho => g.base s hb hs ho
  induction n with
  | zero => exact ⟨f,by simp [many],by rw [term,mulT,app_z_right]⟩
  | succ n ih =>
    obtain ⟨g,hm,he⟩ := ih
    refine ⟨attach v g ht ha,?_,?_⟩
    · change g.fixed ++ branch v M = _
      rw [hm];simp [many,List.range_succ,List.append_assoc]
    change app g.stop (item v x) = _
    rw [he,term,term,mulT_succ',app_assoc]

variable (f : Front)

theorem data_branch (s : After.Base P b) (ht : Tree M x)
    (hs : standard (P ++ (f.fixed ++ branch v M))) (ho : isOT (f.val b (item v x)) = true) :
    Atomic (P ++ (f.fixed ++ branch v M)) ∧
    Snoc.arg (P ++ (f.fixed ++ branch v M)) = f.arg b (item v x) ∧
    Roots (P ++ (f.fixed ++ branch v M)) (f.val b (item v x)) := by
  have hh := cons_read v ht (March.empty 2) (by
    rw [app_z_right];exact isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  rw [List.append_nil,app_z_right] at hh
  have hr := f.reading hh (isOT_app_right (isOT_arg ho))
  exact ⟨hr.shape.atomic s.seed.atomic,hr.roots s.seed s.eq (by simp) hs ho⟩

def Covered (P A : Mat) (y : T) := Tree A y ∧ Low.Range P A

theorem add_all {D : trio.State} (ht : Tree D.1 x) : Adds v D.1 x := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro f P b s hb hs ho
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      rw [hx,item,app_z_right] at ho ⊢
      rw [hm,branch,lift_nil,List.append_nil] at hs ⊢
      exact v.base f s hb hs ho
    let A := P ++ (f.fixed ++ branch v D.1)
    let y := f.val b (item v x)
    let E : trio.State := ⟨A,hs⟩
    obtain ⟨ha,he,hr⟩ := data_branch v f s ht hs ho
    have end_step (ht' : Tree A y) : Graft.Seed A (f.arg b (item v x)) := by
      refine ⟨ha,ht',by rw [he];exact isOT_arg ho,?_⟩
      rw [he,arg,summands_app]
      intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact s.seed.large _ hq
      rw [List.mem_singleton.mp hq];exact Low.part_le _
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · let N := expand D.1 1
      let u := evaluate N
      have ht' := (ht.child hm 1).1
      have h' : Adds v N u := ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht'
      have hc : cof (item v x) = .omega := by
        rw [item,Low.part,Groups.successor ht hm hz,← app_assoc];exact cof_succ_arg _ _
      have hf (n : Nat) : fs y (natT n) = f.val b (mulT (item v u) n) := by
        unfold y
        rw [(f.val_lim b (by simp [item,Low.part]) hc n).2,item,Low.part,Groups.successor ht hm hz,← app_assoc,fs_succ_arg];rfl
      have hy : cof y = .omega := (f.val_lim b (by simp [item,Low.part]) hc 0).1
      have hex (n : Nat) : expand A n = P ++ (f.fixed ++ many (branch v N) n) := by
        have hh := Levels.duplicate (d:=2) (r:=0) (P ++ f.fixed) v.word ht hm hz n
        simpa [A,branch,many,N,List.append_assoc] using hh
      have hh (n : Nat) : Covered P (expand A n) (fs y (natT n)) := by
        have hv : standard (expand A n) := (trio.step E n).2
        have hi := (omega_ot (show isOT y = true from ho) hy n).1
        rw [hf] at hi ⊢
        rw [hex] at hv ⊢
        have hu := copies v ht' h' f n s hb hv hi
        exact ⟨hu.seed.tree,hu.range⟩
      have hv := end_step (Woods.by_fs hs hr hy fun n => (hh n).1)
      exact ⟨⟨hv,he⟩,Low.Range.step hs ha.1 (Low.Range.seed hv) fun n => (hh n).2⟩
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl (n : Nat) : cof (item v x) = .omega ∧
        fs (item v x) (natT n) = item v (fs x (natT n)) := by
      have hco : cof (app v.value x) = .omega := by rw [cof_app _ hx,hc]
      have hs := Normal.omega_psi one hco n
      rw [fs_app _ hx] at hs;exact hs
    have hv := f.val_lim b (by simp [item,Low.part]) (hl 0).1
    have hA (M : Mat) : P ++ (f.fixed ++ branch v M) = (f.limit P ++ v.left) ++ liftBy 3 M := by
      simp [limit,cap,branch,List.append_assoc]
    have hh : Scheme.Solved P (Covered P) E y := by
      refine Scheme.moving_solved ⟨by decide,(hv 0).1,?_⟩ ht hm hz (hA _) hr
        (fun _ _ _ h _ => h.1)
      intro n N hn
      have hi := omega_ot ht.data.2.2.ot hc (n+1)
      let B : trio.State := ⟨N,hn.data.1,hn.data.2.1⟩
      have hlt : rank B < rank D := (Woods.tree_lt hn ht).mpr hi.2
      have ha' : Adds v N (fs x (natT (n+1))) := ih B (BMRank.rank_lt_iff.mp hlt) hn
      have hs' : standard (P ++ (f.fixed ++ branch v N)) := by
        rw [hA];exact Woods.down 3 (by decide) _ ((hA D.1) ▸ hs) hlt.le
      have ht' := (omega_ot (show isOT y = true from ho) (hv 0).1 (n+1)).1
      unfold y at ht' ⊢
      rw [(hv _).2,(hl _).2] at ht' ⊢
      rw [← hA]
      have hu := ha' f s hb hs' ht'
      exact ⟨hu.seed.tree,hu.range⟩
    have hseed := end_step hh.1
    refine ⟨⟨hseed,he⟩,?_⟩
    intro B hc' hp hu
    rcases (Criterion.lex_le (A:=B) (B:=E) hu).eq_or_lt with e|e
    · rw [Common.injective e]
      exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hseed.argOT⟩
    obtain ⟨C,h₁,_,_,h',_⟩ := hh.2 B hc'.1 hp e
    exact h'.2 B hc' hp (Criterion.not_lex h₁)

#print axioms add_all
end Ytosk.Inverse.Inlay.Sub.Front

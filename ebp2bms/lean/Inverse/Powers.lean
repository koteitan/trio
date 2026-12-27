import Inverse.Limit

/-! # Blocks (110)(200)^k and their fundamental sequences -/
namespace Ytosk.Inverse.Powers
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

variable {P M : Mat} {k i j : Nat} {b : T}

def block (k : Nat) : Mat := (1,1,0) :: List.replicate k (2,0,0)
def put (P : Mat) (k : Nat) := P ++ block k
def part (k : Nat) := psi one (natT k) z
def val (b : T) (k : Nat) := psi z (app b (part k)) z

theorem length (P : Mat) (k : Nat) : (put P k).length = P.length + 1 + k := by
  simp [put,block]; omega

theorem start (P : Mat) (k : Nat) : col (put P k) P.length = (1,1,0) :=
  Blocks.col_right P (block k) 0

theorem leaf (h : P.length < i) (hl : i < (put P k).length) :
    col (put P k) i = (2,0,0) := by
  rw [length] at hl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [put,block,col,List.getD_eq_getElem?_getD,List.getElem?_append_right,
    show P.length ≤ P.length+1+i by omega,show P.length+1+i-P.length = i+1 by omega,
    show i < k by omega]

theorem atomic (ha : Atomic P) : Atomic (put P k) := by
  refine ⟨List.length_pos_iff.mp (by rw [length]; omega),?_⟩
  intro i hi hh
  rcases lt_trichotomy i P.length with h|rfl|h
  · rw [← entry_take _ _ h,put,List.take_left]
    exact ha.2 _ hi h
  · rw [e0_of_col (start P k)]; decide
  · rw [e0_of_col (leaf h hh)]; decide

theorem parent (hi : SInvX (put P k)) (ha : Atomic P) :
    par (put P k) 0 P.length = some 0 ∧ par (put P k) 1 P.length = some 0 := by
  have h1 := hi.r01 _ hi.e00
  have hp : par (put P k) 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col (start P k),hi.e00]
    exact ⟨List.length_pos_iff.mpr ha.1,by decide,fun j hj h =>
      (atomic ha (k := k)).2 _ hj (by rw [length]; omega)⟩
  exact ⟨hp,by rw [par,hp,climb,if_pos (by rw [h1,e1_of_col (start P k)]; decide)]⟩

theorem parent_leaf (h : P.length < i) (hl : i < (put P k).length) :
    par (put P k) 0 i = some P.length := by
  rw [par0_spec,e0_of_col (leaf h hl),e0_of_col (start P k)]
  exact ⟨h,by decide,fun j hj h' => by rw [e0_of_col (leaf hj (h'.trans hl))]⟩

theorem upgrade (ha : Atomic P) (hi : SInvX (put P k)) :
    upg (put P k) P.length = none := by
  have hp := parent hi ha
  rw [upg]
  split
  · rfl
  next h =>
    rw [hp.2]
    have hh : P.length+1 < (put P k).length := by have := length P k; omega
    have h0 (r : Nat) : par (put P k) r 0 = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro c hc; have := par_lt _ _ _ _ hc; omega
    simp [leaf (by omega : P.length < P.length+1) hh,hi.e00,hp.1,climb,h0,climb_none]

theorem boundary (ha : Atomic P) (hi : SInvX (put P k)) : Boundary (put P k) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  refine ⟨hp,by rw [length]; omega,previous hp (e0_of_col (start P k))
    (e2_of_col (start P k)),?_,?_⟩
  · intro j c hj hl hu
    rcases hj.eq_or_lt with rfl|hj
    · rw [upgrade ha hi] at hu; contradiction
    rw [upg,if_pos (.inl (e1_of_col (leaf hj hl)))] at hu; contradiction
  · intro j i hj hh he
    rcases hj.eq_or_lt with rfl|hj
    · rw [(parent hi ha).1] at he
      exact .inl (Option.some.inj he).symm
    rw [parent_leaf hj hh] at he
    exact .inr (Option.some.inj he).le

theorem root_kids (ha : Atomic P) (hi : SInvX (put P k)) :
    children (put P k) 0 = children P 0 ++ [P.length] := by
  have hp := List.length_pos_iff.mpr ha.1
  apply children_eq_of (List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
    fun a h b hb => (List.mem_singleton.mp hb).symm ▸ (mem_children h).2⟩)
  intro j
  rw [List.mem_append,List.mem_singleton,mem_children_iff]
  have hl := length P k
  rcases lt_trichotomy j P.length with hj|rfl|hj
  · rw [← par_take _ _ _ hj,put,List.take_left]
    simp [hj,hj.ne]; omega
  · simp [(parent hi ha).1,show P.length < (put P k).length by omega]
  · simp only [not_lt_of_ge hj.le,false_and,hj.ne',or_self,iff_false]
    rintro ⟨h,e⟩
    rw [parent_leaf hj h] at e; exact hp.ne' (Option.some.inj e)

theorem leaves : children (put P k) P.length = List.range' (P.length+1) k := by
  apply children_eq_of (List.pairwise_lt_range' 1)
  intro i
  rw [List.mem_range']
  have hl := length P k
  constructor
  · rintro ⟨hi,he⟩
    have := par_lt _ _ _ _ he
    exact ⟨i-(P.length+1),by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by omega,parent_leaf (by omega) (by omega)⟩

theorem leaf_term {ρ : Valn} (hc : Cons (put P k) ρ) (hi : P.length < i)
    (hl : i < (put P k).length) : cnt (put P k) ρ P.length i = one := by
  have he := leaf hi hl
  have hk : children (put P k) i = [] := by
    apply children_eq_of (by simp)
    intro j
    simp only [List.not_mem_nil,iff_false]
    rintro ⟨hj,hj'⟩
    have := par_lt _ _ _ _ hj'
    rw [parent_leaf (hi.trans this) hj] at hj'; simp at hj'; omega
  obtain ⟨ho,hv⟩ := hc i hl
  rw [Lift.clean (e2_of_col he),ho,oRhs,hv,vRhs,if_pos (e1_of_col he),hk]
  rfl

theorem part_ot (k : Nat) : isOT (part k) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_one,isOT_natT k,rfl,z_le _,?_⟩
  intro g hg
  cases k with
  | zero => contradiction
  | succ k => rw [comps_natT _ _ hg]; exact z_lt_psi _ _ _

theorem part_term {ρ : Valn} (hc : Cons (put P k) ρ) (ha : Atomic P)
    (hi : SInvX (put P k)) : cnt (put P k) ρ 0 P.length = part k := by
  have hl := length P k
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (put P k).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  have hh : (children (put P k) P.length).map (cnt (put P k) ρ P.length) =
      List.replicate k one := by
    rw [List.map_congr_left (g := fun _ => one)
      (fun i h => leaf_term hc (mem_children h).1 (mem_children h).2),
      List.map_const',leaves,List.length_range']
  have he : sumN (List.replicate k one) = natT k := by
    rw [sumN_replicate (show Single one from ⟨isOT_one,z,z,rfl⟩)]
    clear * - k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (psi z z) ih
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  rw [vRhs,e1_of_col (start P k),e2_of_col (start P k),if_neg (by decide),if_pos rfl,
    (parent hi ha).2,vOpt,hroot,upgrade ha hi] at hv
  have hv' : ρ.v P.length = one := hv
  rw [Lift.clean (e2_of_col (start P k)),ho,oRhs,hv',hh,he]
  exact sf_ot (part_ot k)

def Large (P : Mat) (k : Nat) := ∀ q ∈ summands (Snoc.arg P), part k ≤ q

theorem nat_succ (k : Nat) : natT (k+1) = app (natT k) one := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (psi z z) ih

theorem part_le (k : Nat) : Om one ≤ part k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))).le

theorem mono (k : Nat) : part k ≤ part (k+1) := by
  unfold part
  rw [nat_succ]
  exact (psi_lt_psi.mpr (.inr (.inl ⟨rfl,lt_app_of (by decide : one ≠ z)⟩))).le

theorem raw (s : Graft.Seed P b) (h : Large P k) (hs : Std (put P k))
    (hn : put P k ≠ SRO) : Snoc.arg (put P k) = app (Snoc.arg P) (part k) := by
  have hi := (sInvX_std' hs).resolve_left hn
  have he := prefix_terms (boundary s.atomic hi) (show (put P k).take P.length = P from
    List.take_left) hs hn s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [root_kids s.atomic hi,List.map_append,he,List.map_singleton,
    part_term (consistent hs hn) s.atomic hi]
  exact fold (isOT_app_of s.argOT (part_ot k) h)

theorem val_ot (s : Graft.Seed P b) (h : Large P k) : isOT (val b k) = true := by
  have hh : ∀ q ∈ summands b, part k ≤ q := by
    rw [← s.normal]
    exact spArg_summands_ge ⟨one,natT k,rfl⟩ _ _ s.argOT h (by simp [summands])
  have ho := s.tree.data.2.2.ot
  have h1 := isOT_app_of (isOT_arg ho) (part_ot k) hh
  have h2 : natT k < app b (part k) := by
    apply lt_of_lt_of_le (show natT k < Om one from natT_lt_om z k)
    cases b with
    | z => exact part_le k
    | psi a y c =>
      exact le_trans ((part_le k).trans (hh _ List.mem_cons_self))
        (head_le_self (app (psi a y c) (part k)))
  refine isOT_psi_iff.mpr ⟨rfl,h1,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h|h
  · exact lt_of_lt_of_le (comps_lt ho g h) (le_app_self _ _)
  · have hm : g = natT k ∨ g ∈ comps z (natT k) ∨ g = z := by
      simpa [part,comps,one,lt] using h
    rcases hm with rfl|hm|rfl
    · exact h2
    · rw [comps_natT _ _ hm]; exact lt_of_le_of_lt (z_le _) h2
    · exact lt_of_le_of_lt (z_le _) h2

theorem roots (s : Graft.Seed P b) (h : Large P k) (hs : Std (put P k))
    (hn : put P k ≠ SRO) : Roots (put P k) (val b k) := by
  have ht : isOT (Snoc.arg (put P k)) = true := by
    rw [raw s h hs hn]; exact isOT_app_of s.argOT (part_ot k) h
  have ha := atomic (k := k) s.atomic
  have hv := Snoc.root_formula ha hs hn ht
  have ho := val_ot s h
  rw [raw s h hs hn,spArg_app,s.normal,← sp_eq_spArg,sp_fold _ _ ho] at hv
  unfold val
  rw [← hv]
  exact Forest.atom (consistent hs hn) ha hs hn (by rw [hv]; exact ho)

theorem after (s : Graft.Seed P b) (h : Large P k) (ht : Tree (put P k) (val b k)) :
    Graft.Seed (put P k) (app b (part k)) ∧ Large (put P k) k := by
  have he := raw s h ht.data.1 ht.data.2.1
  have hl : Large (put P k) k := by
    unfold Large
    rw [he,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h _ hq
    · rw [show q = part k from List.mem_singleton.mp hq]
  exact ⟨⟨atomic s.atomic,ht,by rw [he]; exact isOT_app_of s.argOT (part_ot k) h,
    fun q hq => (part_le k).trans (hl q hq)⟩,hl⟩

def series (P : Mat) (k n : Nat) := P ++ (List.range n).flatMap (fun _ => block k)
def arg (b : T) (k n : Nat) := app b (mulT (part k) n)

theorem series_succ (P : Mat) (k n : Nat) : series P k (n+1) = put (series P k n) k := by
  simp [series,put,List.range_succ,List.append_assoc]

theorem arg_succ (b : T) (k n : Nat) : arg b k (n+1) = app (arg b k n) (part k) := by
  unfold arg
  rw [app_assoc]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (psi one (natT k)) ih

theorem expand_put (P : Mat) (k n : Nat) : expand (put P (k+1)) n = series P k n := by
  let M := put P (k+1)
  have hl : M.length = P.length+1+(k+1) := length P _
  have hx : P.length < M.length-1 := by omega
  have hc := leaf hx (by omega : M.length-1 < M.length)
  have ht : TRIO.srow M (M.length-1) = 0 := by
    unfold TRIO.srow; rw [← entry_eq,← entry_eq,e2_of_col hc,e1_of_col hc]; rfl
  have hr : par M (TRIO.srow M (M.length-1)) (M.length-1) = some P.length := by
    rw [ht]; exact parent_leaf hx (by omega : M.length-1 < M.length)
  have hh : M = P ++ block k ++ [(2,0,0)] := by
    simp [M,put,block,List.replicate_succ',List.append_assoc]
  have he (a : Nat) : TRIO.gcopy M P.length (M.length-1-P.length) 0 0 a = block k := by
    apply List.ext_getElem
    · simp [block]; omega
    intro j hj hj'
    have hjk : j < k+1 := by simpa [block] using hj'
    have hk : P.length+j < M.length := by omega
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,ite_self,
      Nat.add_zero,← entry_eq,← col_eq_entries]
    simp [col,List.getD_eq_getElem?_getD,hk]
    simp [hh,List.append_assoc,List.getElem_append_right,List.getElem_append_left,hj']
  change expand M n = _
  rw [expand_eq_gexp_t0 _ n (by omega) (by rw [← entry_eq,e0_of_col hc]; simp) hr ht]
  have htake : M.take P.length = P := List.take_left
  simp only [TRIO.gexp,TRIO.gcopies,he,htake,series]

theorem part_cof (k : Nat) : cof (part (k+1)) = .omega := by
  have h : isSucc (natT (k+1)) = true := by
    rw [nat_succ,isSucc_app _ (by decide : one ≠ z)]; rfl
  rw [part,cof,if_neg (by intro he; contradiction),if_pos h]

theorem val_cof (b : T) (k : Nat) : cof (val b (k+1)) = .omega := by
  have hn : part (k+1) ≠ z := by intro h; contradiction
  have he : isSucc (app b (part (k+1))) = false := by rw [isSucc_app _ hn]; rfl
  rw [val,cof,if_neg (fun h => hn (app_eq_z h).2),if_neg (by rw [he]; decide),
    cof_app _ hn,part_cof]

theorem val_fs (b : T) (k n : Nat) :
    fs (val b (k+1)) (natT n) = psi z (arg b k n) z := by
  have hn : part (k+1) ≠ z := by intro h; contradiction
  have he : isSucc (app b (part (k+1))) = false := by rw [isSucc_app _ hn]; rfl
  rw [val,fs,if_neg (fun h => hn (app_eq_z h).2),if_neg (by rw [he]; decide),
    cof_app _ hn,part_cof]
  simp only
  rw [fs_app _ hn,part,nat_succ,fs_succ_arg]; rfl

theorem iterate (k : Nat)
    (ih : ∀ {Q : Mat} {c : T}, Graft.Seed Q c → Large Q k →
      Std (put Q k) → put Q k ≠ SRO →
      Graft.Seed (put Q k) (app c (part k)) ∧ Large (put Q k) k)
    (s : Graft.Seed P b) (h : Large P (k+1)) (hs : Std (put P (k+1))) (n : Nat) :
    Graft.Seed (series P k n) (arg b k n) ∧ Large (series P k n) k := by
  induction n with
  | zero =>
    simp [series,arg,mulT,app_z_right]
    exact ⟨s,fun q hq => (mono k).trans (h q hq)⟩
  | succ n ind =>
    have hx : Std (series P k (n+1)) ∧ series P k (n+1) ≠ SRO := by
      rw [← expand_put]
      exact ⟨.exp _ hs,expand_ne_SRO hs _⟩
    rw [series_succ] at hx
    rw [series_succ,arg_succ]
    exact ih ind.1 ind.2 hx.1 hx.2

/-- Appending an ordered block preserves the hypotheses for the next block. -/
theorem extend (k : Nat) {P : Mat} {b : T} (s : Graft.Seed P b) (h : Large P k)
    (hs : Std (put P k)) (hn : put P k ≠ SRO) :
    Graft.Seed (put P k) (app b (part k)) ∧ Large (put P k) k := by
  induction k generalizing P b with
  | zero => exact after s h (advance s hs hn).tree
  | succ k ih =>
    have kids := iterate k ih s h hs
    have hr := roots s h hs hn
    apply after s h
    refine .node (fun n => psi z (arg b k n) z) hs hn hr ?_ ?_ ?_
    · intro n _
      rw [expand_put]
      exact (kids n).1.tree
    · intro n _
      change psi z (arg b k n) z < _
      rw [← val_fs]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [val_cof]; exact ⟨n,rfl⟩⟩).2
    · intro y hy hl
      obtain ⟨n,hh⟩ := fs_cof_omega _ hr.ot (val_cof b k) _ hy hl
      rw [val_fs] at hh
      exact ⟨n,hh.le⟩

def summit : Mat := Series.summit ++ [(3,0,0)]
def lastArg := app Lift.W (psi one wT z)
def ceiling : T := psi z lastArg z

theorem summit_std : Std summit := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 4 (by decide)
  have h5 := std_take (Std.exp 2 h4) 4 (by decide)
  have h6 := std_take (Std.exp 2 h5) 4 (by decide)
  have h7 := std_take (Std.exp 2 h6) 5 (by decide)
  have h8 := std_take (Std.exp 2 h7) 5 (by decide)
  exact std_take (Std.exp 2 h8) 5 (by decide)

theorem summit_step (k : Nat) : expand summit k = put highM.1 k := by
  change Tower.peak ++ (List.range k).flatMap (fun a => [(2+a*0,0+a*0,0)]) = _
  simp [put,block,Tower.peak,highM]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.replicate_succ']
    simp_all

theorem high_large (k : Nat) : Large highM.1 k := by
  intro q hq
  change q ∈ [Lift.W] at hq
  rw [List.mem_singleton.mp hq]
  exact (psi_lt_psi.mpr (.inl (by decide : one < wT))).le

theorem seed (k : Nat) : Graft.Seed (put highM.1 k) (app Lift.W (part k)) := by
  have hs : Std (put highM.1 k) ∧ put highM.1 k ≠ SRO := by
    rw [← summit_step]
    exact ⟨.exp _ summit_std,expand_ne_SRO summit_std _⟩
  exact (extend k (Series.seed 0) (high_large k) hs.1 hs.2).1

private theorem fs_psi_omega {a X η : T} (hX : X ≠ z) (hs : isSucc X = false) (hc : cof X = .omega) :
    fs (psi a X z) η = psi a (fs X η) z := by
  rw [fs,if_neg hX,if_neg (by rw [hs]; simp),hc]

theorem summit_fs (n : Nat) : fs ceiling (natT n) = val Lift.W n := by
  have he : fs wT (natT n) = natT n := by
    have h : fs wT (natT n) = mulT one n := fs_succ_arg z z n
    rw [h]
    clear h
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (psi z z) ih
  unfold ceiling lastArg
  rw [fs_psi_omega (by decide) (by decide) (by decide),fs_app _ (by decide),
    fs_psi_omega (by decide) (by decide) (by decide),he]; rfl

theorem kids (n : Nat) : Tree (expand summit n) (val Lift.W n) := by
  rw [summit_step]
  exact (seed n).tree

theorem summit_atomic : Atomic summit := by
  refine ⟨by decide,?_⟩
  intro i hi h
  change i < 5 at h
  interval_cases i <;> decide

theorem summit_tree : Tree summit ceiling := by
  have he : (valuation summit).o 0 = ceiling := by decide
  have hr : Roots summit ceiling := by
    rw [← he]
    exact atom (consistent summit_std (by decide)) summit_atomic summit_std (by decide)
      (by rw [he]; decide)
  have hc : cof ceiling = .omega := by decide
  refine .node (val Lift.W) summit_std (by decide) hr (fun n _ => kids n) ?_ ?_
  · intro n _
    rw [← summit_fs]
    exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).2
  · intro y hy hl
    obtain ⟨n,hn⟩ := fs_cof_omega _ hr.ot hc _ hy hl
    rw [summit_fs] at hn
    exact ⟨n,hn.le⟩

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : Series.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex Series.summit summit := by
    simp [Series.summit,Tower.peak,summit,TRIO.seqlex,TRIO.collt]
  have hr := Interval.reach_lex segment.last Series.segment.last (by change Series.summit ≠ []; decide) he
  exact h.trans hr.to_reflTransGen

theorem contains_high : segment.Inside highM := includes Series.contains_high

theorem extends_series {a : Term} (h : Series.segment.run? a = some M) : segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := Series.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm ceiling) = some summit := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + psi_1(omega))"
  "拡張ブーフホルツの psi_0(W_w + psi_1(w)) 以下"
  "standard BM4 matrices through (000)(111)(110)(200)(300)"
  "(000)(111)(110)(200)(300) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem raw_image (M : Mat) : (∃ a, segment.toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit M :=
  segment.raw_image contains_high M

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem rank_of_run {a : Term} (h : segment.run? a = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a := segment.rank_of_run h

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

theorem summit_seed : Graft.Seed summit lastArg := by
  refine ⟨summit_atomic,summit_tree,by decide,?_⟩
  intro q hq
  change q ∈ [Lift.W,psi one wT z] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl <;> decide

theorem exponent (k : Nat) :
    BMRank.idx ⟨⟨put highM.1 k,(seed k).tree.data.1,(seed k).tree.data.2.1⟩,(seed k).atomic⟩ =
      Ordinal.log Ordinal.omega0 (Ord.psi (BMRank.value (app Lift.W (part k))) 0) := by
  let A : BMRank.Single := ⟨⟨put highM.1 k,(seed k).tree.data.1,(seed k).tree.data.2.1⟩,(seed k).atomic⟩
  have ht : Certified (put highM.1 k) := by unfold Certified; rw [(seed k).tree.eval]; exact (seed k).tree
  have h := ((BMRank.index_iff A).mp (BMRank.of_tree ht)).2
  change BMRank.idx A = Ordinal.log Ordinal.omega0 (BMRank.value (evaluate (put highM.1 k))) at h
  rw [(seed k).tree.eval] at h
  simpa only [BMRank.value,writeTerm,Term.val_cons,Term.val_nil,add_zero] using h

theorem run_put (k : Nat) :
    segment.run? (writeTerm (val Lift.W k)) = some (put highM.1 k) := by
  rw [← summit_step]
  refine segment.run_iff.mpr ⟨⟨trio.step segment.last k,rfl,?_⟩,?_⟩
  · exact .single ⟨by change summit ≠ []; decide,k,rfl⟩
  rw [read_write]; exact Tower.val (kids k)

theorem run_series (k n : Nat) :
    segment.run? (writeTerm (psi z (arg Lift.W k n) z)) = some (series highM.1 k n) := by
  obtain ⟨⟨A,ha,hi⟩,_⟩ := segment.run_iff.mp (run_put (k+1))
  have hn : A.1 ≠ [] := by rw [ha]; exact (seed (k+1)).atomic.1
  refine segment.run_iff.mpr ⟨⟨trio.step A n,?_,segment.down hi ⟨hn,n,rfl⟩⟩,?_⟩
  · change expand A.1 n = _
    rw [ha,expand_put]
  rw [read_write]
  exact Tower.val (iterate k (fun s h => extend k s h) (Series.seed 0)
    (high_large (k+1)) (seed (k+1)).tree.data.1 n).1.tree

end Ytosk.Inverse.Powers
#print axioms Ytosk.Inverse.Powers.extend
#print axioms Ytosk.Inverse.Powers.summit_tree
#print axioms Ytosk.Inverse.Powers.summit_seed
#print axioms Ytosk.Inverse.Powers.run_put
#print axioms Ytosk.Inverse.Powers.run_series
#print axioms Ytosk.Inverse.Powers.exponent
#print axioms Ytosk.Inverse.Powers.rank_val
#print axioms Ytosk.Inverse.Powers.run_iff_rank
#print axioms Ytosk.Inverse.Powers.rank_inverse_iff_above

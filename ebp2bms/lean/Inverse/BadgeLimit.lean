import Inverse.BadgeResolve
/-! # The first positive diagonal with a row-two marker -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}
open Normal (omega_psi omega_ot)
open Scheme (Solved Induct solved_seq moving_solved solve_cap)

open Groups (Protected)
open Woods (split_children)
open Low (part)

theorem expand_copy (h : C ≠ [] ∧ col C 0 = (k,r+1,0)) (B : Mat)
    (hp : par (B ++ C ++ [(d,r+2,0)]) 1 (B++C).length = some B.length) (n : Nat) :
    expand (B ++ C ++ [(d,r+2,0)]) n = B ++ copies C (d-k) n := by
  let N := B ++ C ++ [(d,r+2,0)]
  have hl := List.length_pos_iff.mpr h.1
  have he : N.length-1 = (B++C).length := by simp [N]
  have ht : TRIO.srow N (N.length-1) = 1 := by rw [he]; unfold N; rw [Sibling.row]; rfl
  have hc : col N (B++C).length = (d,r+2,0) := Blocks.col_right _ [(d,r+2,0)] 0
  have hb : col N B.length = (k,r+1,0) := by
    rw [← col_take _ (by simp; omega : B.length < (B++C).length),show N.take (B++C).length =
      B++C from List.take_left]
    exact (Blocks.col_right B C 0).trans h.2
  have hh : par N (TRIO.srow N (N.length-1)) (N.length-1) = some B.length := by
    rw [ht,he]; exact hp
  have hg (j : Nat) : TRIO.gcopy N B.length C.length (d-k) 0 j = liftBy (j*(d-k)) C := by
    rw [lift_shift,TRIO.shiftr01]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < C.length := by simpa using hi
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      ite_self,Nat.add_zero,← entry_eq]
    have hcol : col N (B.length+i) = C[i] := by
      rw [← col_take _ (by simp; omega : B.length+i < (B++C).length),
        show N.take (B++C).length = B++C from List.take_left, Blocks.col_right]
      simp [col,List.getD_eq_getElem?_getD,hi']
    exact congrArg (fun c => (c.1+j*(d-k),c.2)) hcol
  have hx : N.take B.length = B := by simp [N,List.append_assoc]
  change expand N n = _
  rw [expand_eq_gexp _ n (by simp [N]; omega) (fun h' => by
    have := h'.2.1; rw [he,← entry_eq,e1_of_col hc] at this; omega) hh,ht,he]
  simp only [← entry_eq,e0_of_col hb,e0_of_col hc]
  simp [TRIO.gexp,hx,TRIO.gcopies,hg,copies]

theorem Reading.raw (h : Reading 1 M x) (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hm : M ≠ []) (hs : standard (P ++ M)) (ht : isOT (app b x) = true) :
    Snoc.arg (P ++ M) = app b x := by
  have hw := h.shape
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++M) (valuation (P++M)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := h.read hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic hw hi hm (by simpa [Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hx : isOT (app (sumN (Graft.terms P)) x) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [he]; exact ht

  unfold Snoc.arg
  rw [split_children,List.map_append,hsuf,hh,← he]; exact fold hx

def pair (d : Nat) := marked 0 d []
def limit (P : Mat) := P ++ pair 1 ++ [(2,2,0)]
def spine (d n : Nat) := copies (pair d) 1 n
def next (x : T) := node 0 (app Lift.W x)
def series (n : Nat) : T := next^[n] z
def apex := app Lift.W (Om two)
def ceiling (b : T) := if b = Lift.W then psi z apex z else wrap b (node 0 apex)

theorem expand_limit (P : Mat) (n : Nat) : expand (limit P) n = P ++ spine 1 n := by
  apply expand_copy (k := 1) (r := 0) (d := 2) (C := pair 1) ⟨by decide,rfl⟩
  let N := limit P
  have hh : col N (P++pair 1).length = (2,2,0) := Blocks.col_right _ [(2,2,0)] 0
  have he (i : Nat) : col N (P.length+i) = col [(1,1,0),(2,2,1),(2,2,0)] i := by
    rw [show N = P ++ [(1,1,0),(2,2,1),(2,2,0)] by simp [N,limit,pair,marked]]
    exact Blocks.col_right _ _ i
  have hc : col N P.length = (1,1,0) := he 0
  have hp : par N 0 (P++pair 1).length = some P.length := by
    rw [par0_spec,e0_of_col hh,e0_of_col hc,List.length_append,show (pair 1).length = 2 from rfl]
    refine ⟨by omega,by decide,?_⟩
    intro i hi hi'
    rw [show i = P.length+1 by omega,e0_of_col (he 1)]
  change par N 1 _ = _
  rw [par,hp,climb,if_pos (by rw [e1_of_col hh,e1_of_col hc];decide)]

theorem spine_succ (d n : Nat) : spine d (n+1) = marked 0 d (spine (d+1) n) := by
  rw [spine,spine,copies,copies,Nat.add_comm n 1,List.range_add,List.flatMap_append,
      List.flatMap_map]
  simp [pair,marked,lift_shift,TRIO.shiftr01,Nat.add_comm,Nat.add_left_comm]

theorem line (d n : Nat) : Row d (spine d n) (series n) := by
  induction n generalizing d with
  | zero => exact .nil
  | succ n ih =>
    rw [spine_succ,series,Function.iterate_succ_apply']
    exact Row.join .nil (ih _).line

theorem rep (P : Mat) (b : T) (n : Nat) :
    Rep P b (expand (limit P) n) (wrap b (series n)) :=
  ⟨_,_,(line 1 n).line,expand_limit _ _,rfl⟩

theorem read_top : Reading 1 (marked 0 1 [(2,2,0)]) (node 0 apex) := by
  have hg : Reading 1 [] z := by simpa [lift_nil] using ground empty_tree 1
  have hh : Reading 2 [(2,2,0)] (Om two) :=
    ⟨layout ((Word.nil 3).single 1),by decide,
      (record ((Word.nil 3).single 1) (by decide)).read⟩
  exact Reading.mark (r := 0) hh hg (by decide)

theorem arg_large (h : Gaps.High P) (hn : Snoc.arg P ≠ Lift.W) : apex ≤ Snoc.arg P := by
  by_contra! hl
  obtain ⟨u,he,hu,hl'⟩ := between_app (A := Lift.W) (x := z) (y := Om two)
    (by simpa using h.large.lt_of_ne hn.symm) hl.le
  have hm : head u ∈ summands (Snoc.arg P) := by
    rw [he,summands_app]; apply List.mem_append_right
    cases u with
    | z => exact (lt_irrefl _ hu).elim
    | psi => exact List.mem_cons_self
  have hh : head u < Om two := (head_le_self _).trans_lt ((app_lt_app_left_iff _).mp
    (by rw [← he]; exact hl))
  cases u with
  | z => exact (lt_irrefl _ hu).elim
  | psi a b c =>
    have ha : a < two := psi_lt_om_iff.mp hh
    have hg := h.big (succ b) _ hm
    apply hg.not_gt
    rcases lt_or_ge a one with h'|h'
    · exact psi_lt_psi_z_iff.mpr (.inl h')
    rcases h'.eq_or_lt with h'|h'
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨h'.symm,lt_succ_self _⟩)
    exact (ha.not_ge (succ_le_of_lt h')).elim


theorem arg_ot (h : Gaps.High P) : isOT (app (Snoc.arg P) (node 0 apex)) = true :=
  isOT_app_of h.base.seed.argOT read_top.ot (h.big _)

theorem ceiling_ot (h : Gaps.High P) : isOT (ceiling (Snoc.arg P)) = true := by
  rw [ceiling]
  split
  · decide
  rename_i hn
  have ht := arg_ot h
  have hl : apex < app (Snoc.arg P) (node 0 apex) :=
    (arg_large h hn).trans_lt (by
      have hx := (app_lt_app_left_iff (Snoc.arg P)).mpr (show z < node 0 apex from z_lt_psi _ _ _)
      rwa [app_z_right] at hx)
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt h.base.seed.tree.data.2.2.ot g h').trans_le (le_app_self _ _)
  apply lt_of_le_of_lt _ hl
  have hh : ∀ q ∈ comps z (node 0 apex), q ≤ apex := by decide
  exact hh _ h'

theorem limit_data (h : Gaps.High P) (hs : standard (limit P)) :
    isOT (Snoc.arg (limit P)) = true ∧ Roots (limit P) (ceiling (Snoc.arg P)) := by
  have he : limit P = P ++ marked 0 1 [(2,2,0)] := by simp [limit,pair,marked]
  have ha : Atomic (limit P) := he.symm ▸ read_top.shape.atomic h.base.seed.atomic
  have hv : Snoc.arg (limit P) = app (Snoc.arg P) (node 0 apex) := by
    rw [he] at hs ⊢
    exact read_top.raw h.base.seed rfl (by decide) hs (arg_ot h)
  have ho : isOT (Snoc.arg (limit P)) = true := by rw [hv];exact arg_ot h
  have hr := Snoc.root_formula ha hs.1 hs.2 ho
  rw [hv,spArg_app,h.base.seed.normal] at hr
  have hh : psi z (spArg z (Snoc.arg P) (node 0 apex)) z = ceiling (Snoc.arg P) := by
    rw [ceiling]
    split
    · rename_i he;rw [he];rfl
    rename_i hn
    have hu := step_append read_top.ot (arg_ot h) (a := z) (fun hl => ((arg_large h hn).not_gt hl).elim)
    exact congrArg (fun x => psi z x z) hu
  rw [hh] at hr
  refine ⟨ho,?_⟩
  rw [← hr]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hr];exact ceiling_ot h)

theorem series_succ (n : Nat) : series (n+1) = next (series n) := Function.iterate_succ_apply' ..

theorem series_strict : StrictMono series := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero => exact z_lt_psi _ _ _
  | succ n ih =>
    rw [series_succ (n+1),series_succ n]
    rw [series_succ] at ih
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr ih⟩)

theorem fs_apex (x : T) : fs apex x = app Lift.W x := by
  rw [apex,fs_app _ (by decide)]
  rfl

theorem gam_apex (n : Nat) : gam one apex n = series n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gam,ih,fs_apex,series_succ];rfl

theorem limit_cof (b : T) : cof (ceiling b) = .omega := by
  unfold ceiling
  split
  · rfl
  apply (omega_psi _ _ 0).1
  rw [cof_app _ (by simp [node])];rfl

theorem limit_fs (b : T) (n : Nat) :
    fs (ceiling b) (natT n) = wrap b (series (if b = Lift.W then n else n+1)) := by
  rw [ceiling]
  split
  · rename_i he
    rw [he,fs_psi_diag (by decide) (show cof apex = .big one from rfl) (by decide),
      gam_apex,fs_apex];rfl
  have hc : cof (app b (node 0 apex)) = .omega := by rw [cof_app _ (by simp [node])];rfl
  rw [wrap,(omega_psi _ hc _).2,fs_app _ (by simp [node]),node,
    fs_psi_diag (by decide) (show cof apex = .big one from rfl) (by decide),gam_apex,fs_apex,series_succ];rfl

theorem solved (h : Gaps.High P) (hs : standard (limit P)) :
    Solved P (Rep P (Snoc.arg P)) ⟨_,hs⟩ (ceiling (Snoc.arg P)) := by
  apply solved_seq (by change limit P ≠ [];simp [limit]) (limit_data h hs).2 (limit_cof _)
  · intro n
    refine ⟨_,rep P _ _,?_⟩
    have ht := omega_ot (ceiling_ot h) (limit_cof _) (if Snoc.arg P = Lift.W then n+2 else n+1)
    rw [limit_fs] at ht ⊢
    have he : (if Snoc.arg P = Lift.W then (if Snoc.arg P = Lift.W then n+2 else n+1)
        else (if Snoc.arg P = Lift.W then n+2 else n+1)+1) = n+2 := by split <;>simp_all
    rw [he] at ht
    exact ⟨ht.1,(wrap_lt _ (series_strict (by split <;>omega))).le,ht.2⟩
  intro E _ _ he ho
  exact (resolve ⟨h.base.seed,rfl⟩ h.large he ho).1

theorem tree (h : Gaps.High P) (hs : standard (limit P)) :
    Tree (limit P) (ceiling (Snoc.arg P)) := (solved h hs).1

theorem full_range (h : Gaps.High P) (hs : standard (limit P)) : Low.Range P (limit P) := by
  intro E hc hp he
  let D : trio.State := ⟨_,hs⟩
  rcases (Criterion.lex_le (A := E) (B := D) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    change Snoc.Ready (limit P)
    refine ⟨?_,(limit_data h hs).1⟩
    unfold Certified;rw [(tree h hs).eval];exact tree h hs
  obtain ⟨B,hb,_,v,hv,ho⟩ := (solved h hs).2 E hc.1 hp hh
  exact range (D := B) ⟨h.base.seed,rfl⟩ h.large hv ho E hc hp (Criterion.not_lex hb)

#print axioms tree
#print axioms full_range
end Ytosk.Inverse.Badge

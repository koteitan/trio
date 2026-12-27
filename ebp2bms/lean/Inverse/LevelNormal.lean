import Inverse.LevelRange

/-! # Reading a node whose argument is standard but whose result needs sf -/
namespace Ytosk.Inverse.Levels
open T Forest Graft Groups
open Woods (list split_children)
open Stack (Tree Roots)
open Principal (standard)
variable {P N M L : Mat} {d r i p : Nat} {x y b : T} {ρ : Valn}

theorem read_node (hw : Word (d+1) M x) (ho : isOT x = true)
    (h : Window N d i ((d,r+1,0)::M)) (ha : Seat N p d i)
    (hs : SInvX N) (hc : Cons N ρ) (hf : FinitePath N ρ p) :
    (list N p i (i+((d,r+1,0)::M).length)).map (cnt N ρ p) = [sf (node r x)] ∧
    ∀ j k, i ≤ j → j < i+((d,r+1,0)::M).length → upg N j = some k → i ≤ k := by
  have ht := h.size
  rw [List.length_cons] at ht
  have hi : i < N.length := by omega
  have h' : Window N d i ((d,r+1,0)::(M++[])) := by simpa
  obtain ⟨he,h₁,h₂⟩ := h'.cons (Word.nil d)
  have hp := ha.child hs hi he
  have hu := ha.plain hs hi he (h₁.next_clean hw)
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨hl,hl'⟩ := read hw h₁ hp hs hc hpv ho
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (summands x) = x := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := x) (by simpa [sumN_nil] using ho)
    have he' := list_cons h' hw (Word.nil d) hs ha
    rw [List.append_nil] at he'
    rw [he',List.map_cons,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,hl,hh]
    have hz := (read (Word.nil d) h₂ (h'.tail_seat hw (Word.nil d) ha) hs hc hf rfl).1
    rw [hz]; rfl
  intro j k hj hj' hu'
  rw [List.length_cons] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  exact Nat.le_of_lt (hl' _ _ hj (by omega) hu')

theorem outer (s : Graft.Seed P b) (he : Snoc.arg P = b) (hw : Word 2 M x)
    (hs : standard (P ++ (1,1,0)::M)) (ho : isOT x = true)
    (hy : sf (node 0 x) = psi one y z) (ht : isOT (psi z (app b (Low.part y)) z) = true) :
    Snoc.arg (P ++ (1,1,0)::M) = app b (Low.part y) ∧
    Roots (P ++ (1,1,0)::M) (psi z (app b (Low.part y)) z) := by
  let R := (1,1,0)::M
  have hi : SInvX (P++R) := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++R) 1 P.length R := ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  have hf : FinitePath (P++R) (valuation (P++R)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le, (consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl]; rfl
  obtain ⟨hsuf,hp⟩ := read_node hw ho (r := 0) hv ha hi (consistent hs.1 hs.2) hf
  have hb := protect s.atomic (hw.single 0) hi (by simp) (by simpa [Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hx : isOT (app (sumN (Graft.terms P)) (Low.part y)) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [he]; exact isOT_arg ht
  have hv' : Snoc.arg (P ++ (1,1,0)::M) = app b (Low.part y) := by
    unfold Snoc.arg
    rw [split_children,List.map_append,hsuf,hy,hh,← he]
    exact fold hx
  refine ⟨hv',?_⟩
  have hat := (hw.single 0).atomic s.atomic
  have hr := Snoc.root_formula hat hs.1 hs.2 (by rw [hv']; exact isOT_arg ht)
  have hn := s.normal
  rw [he] at hn
  rw [hv',spArg_app,hn,← sp_eq_spArg,sp_fold _ _ ht] at hr
  rw [← hr]
  exact Forest.atom (consistent hs.1 hs.2) hat hs.1 hs.2 (by rw [hr]; exact ht)

def W3 := Om (idx 2)
def limit (P : Mat) := Woods.limit P ++ [(3,3,0)]
def ceiling (b : T) := Low.val b W3

theorem normal : sf (node 0 (node 1 W3)) = Low.part W3 := by decide
theorem not_ot : isOT (node 0 (node 1 W3)) = false := by decide
theorem inner_ot : isOT (node 1 W3) = true := by decide

theorem at_limit (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hs : standard (limit P)) (ht : isOT (ceiling b) = true) :
    Snoc.arg (limit P) = app b (Low.part W3) ∧ Roots (limit P) (ceiling b) := by
  have hw : Word 2 [(2,2,0),(3,3,0)] (node 1 W3) :=
    ((Word.nil 4).single 2).single 1
  simp only [limit,Woods.limit,diag,List.append_assoc,List.cons_append,List.nil_append] at hs ⊢
  exact outer s he hw hs inner_ot normal ht

#print axioms at_limit

theorem ceiling_ot (hb : W3 ≤ b) (s : Graft.Seed P b) (h : Low.Large P (W3)) : isOT (ceiling b) = true := by
  have hh : ∀ q ∈ summands b, Low.part (W3) ≤ q := by
    rw [← s.normal]
    exact spArg_summands_ge ⟨one,W3,rfl⟩ _ _ s.argOT h (by simp [summands])
  have ho := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg ho) (by decide : isOT (Low.part (W3)) = true) hh
  have hl : W3 < app b (Low.part W3) := by
    have hx := (app_lt_app_left_iff b).mpr (show z < Low.part (W3) from z_lt_psi _ _ _)
    rw [app_z_right] at hx; exact hb.trans_lt hx
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have he : g = W3 ∨ g = z := by
    change g ∈ [W3,z,z,z,z,z] at h'; simpa using h'
  rcases he with rfl|rfl
  · exact hl
  exact (z_le _).trans_lt hl

theorem span2 : Span 1 2 [(2,2,0)] 3 (node 1) := .start .nil

theorem limit_par (P : Mat) : par (limit P) 1 (Woods.limit P).length = some (diag P).length := by
  have h1 : col (limit P) (Woods.limit P).length = (3,3,0) :=
    Blocks.col_right _ [(3,3,0)] 0
  have h2 : col (limit P) (diag P).length = (2,2,0) := by
    rw [limit,Woods.limit,List.append_assoc]; exact Blocks.col_right _ [(2,2,0),(3,3,0)] 0
  have hp : par (limit P) 0 (Woods.limit P).length = some (diag P).length := by
    rw [par0_spec,e0_of_col h1,e0_of_col h2,Woods.length,diag_len]
    exact ⟨by omega,by decide,by intro j hj hj'; omega⟩
  rw [par,hp,climb,if_pos (by rw [e1_of_col h2,e1_of_col h1]; decide)]

theorem limit_expand (P : Mat) (n : Nat) :
    expand (limit P) n = diag P ++ copies [(2,2,0)] 1 n :=
  expand_span span2 _ (limit_par P) n

theorem limit_fs (b : T) (n : Nat) :
    fs (ceiling b) (natT n) = Low.val b ((node 1)^[n] z) := by
  have hg (m : Nat) : gam two W3 m = (node 1)^[m] z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [gam,ih,Function.iterate_succ_apply']; rfl
  rw [ceiling,Low.val_fs _ _ rfl,Low.part,
    fs_psi_diag (by decide) (show cof W3 = .big two from rfl) (by decide),hg]; rfl

theorem rep_fs (P : Mat) (b : T) (n : Nat) :
    Represents P b (expand (limit P) n) (fs (ceiling b) (natT n)) := by
  rw [limit_expand,limit_fs,diag,List.append_assoc]
  exact ⟨_,_,(span2.iterate n).single 0,rfl,rfl⟩

theorem limit_tree (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hs : standard (limit P)) (ht : isOT (ceiling b) = true) :
    Tree (limit P) (ceiling b) := by
  have hc : cof (ceiling b) = .omega := Low.val_cof _ _ rfl
  apply Woods.by_fs hs (at_limit s he hs ht).2 hc
  intro n
  exact resolve (D := ⟨_,.exp n hs.1,expand_ne_SRO hs.1 _⟩) s he (rep_fs P b n)
    (fs_ot_lt ht ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).1

theorem range_limit (s : Graft.Seed P b) (he : Snoc.arg P = b)
    (hs : standard (limit P)) (ht : isOT (ceiling b) = true) : Low.Range P (limit P) := by
  have hc : cof (ceiling b) = .omega := Low.val_cof _ _ rfl
  have hv := limit_tree s he hs ht
  have hr : Snoc.Ready (limit P) := by
    refine ⟨?_,?_⟩
    · unfold Certified; rw [hv.eval]; exact hv
    rw [(at_limit s he hs ht).1]; exact isOT_arg ht
  apply Low.Range.step hs (by simp [limit]) hr
  intro n
  exact range (D := ⟨_,.exp n hs.1,expand_ne_SRO hs.1 _⟩) s he (rep_fs P b n)
    (fs_ot_lt ht ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩).1

#print axioms limit_tree
#print axioms range_limit
def next (P : Mat) := diag P ++ [(2,2,1)]
def stairs (n : Nat) : Mat := (List.range n).map (fun j => (1+j,1+j,0))

theorem stairs_eq (P : Mat) (n : Nat) : expand (next P) n = P ++ stairs n := by
  have hl : (next P).length = P.length+2 := by simp [next,diag_len]
  have hh : (next P).length-1 = (diag P).length := by rw [hl,diag_len]; omega
  have hc : col (next P) (diag P).length = (2,2,1) := Blocks.col_right _ [(2,2,1)] 0
  have hd : col (next P) P.length = (1,1,0) := Sibling.last_diag _ _
  have ht : TRIO.srow (next P) ((next P).length-1) = 2 := by rw [hh,next,Sibling.row]; rfl
  have hp : par (next P) (TRIO.srow (next P) ((next P).length-1)) ((next P).length-1) =
      some P.length := by
    rw [ht,hh,par,show par (next P) 1 (diag P).length = some P.length from
      Sibling.last_parent_one _ _ (by decide) (by decide),climb,
      if_pos (by rw [e2_of_col hd,e2_of_col hc]; decide)]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [hh,← entry_eq,e0_of_col hc] at this; contradiction) hp,ht,hh]
  have hg (k : Nat) : TRIO.gcopy (next P) P.length 1 1 1 k = [(1+k,1+k,0)] := by
    simp [TRIO.gcopy,← entry_eq,e0_of_col hd,e1_of_col hd,e2_of_col hd,
      TRIO.le1_refl (by omega : P.length < (next P).length)]
  have hx : (next P).take P.length = P := by rw [next,diag,List.append_assoc,List.take_left]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,diag_len,hx,TRIO.gcopies,hg,stairs]
  induction List.range n with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem standard_limit (hs : standard (next P)) : standard (limit P) := by
  have he : expand (next P) 3 = limit P := by
    rw [stairs_eq,limit,Woods.limit,diag,List.append_assoc,List.append_assoc]; rfl
  rw [← he]; exact ⟨.exp 3 hs.1,expand_ne_SRO hs.1 3⟩

#print axioms stairs_eq
end Ytosk.Inverse.Levels

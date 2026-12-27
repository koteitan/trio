import Inverse.Spans
/-! # Changing or repeating a marker carrying a nonempty matrix -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift Sound)
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
variable {L S : Cargo}

open Normal (Stable stable_low omega_psi omega_ot many)
variable {g v : T}
theorem repeat_tag {L : Mat} (A : Mat) (hw : Floor (d+1) L) (n : Nat) :
    expand (A ++ (d,r+1,1)::L ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,1)::L) := by
  let R := A ++ (d,r+1,1)::L
  let N := R ++ [(d+1,0,0)]
  have hl : R.length = A.length+1+L.length := by simp [R]; omega
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (d+1,0,0) := Blocks.col_right R [(d+1,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : A.length < R.length),show N.take R.length = R from List.take_left]
      have hv : col R A.length = (d,r+1,1) := Blocks.col_right _ ((d,r+1,1)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,r+1,1)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (A ++ [(d,r+1,1)]).length ≤ i by simp;omega)
    simp only [List.length_append] at hi'
    rw [← show ix (A++[(d,r+1,1)]) k = ((A++[(d,r+1,1)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
    exact hw (by omega)
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,r+1,1)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,r+1,1)::L).length 0 0 j = (d,r+1,1)::L :=
    Woods.same_copy A _ _ j
  simp only [hd]

theorem stable_upper (p : T) (hv : v ≠ z)
    (h : ∀ q ∈ summands v, ∃ w, q = upper w)
    (ho : isOT (app p (upper y)) = true) : Stable (app p (upper y)) (app p v) := by
  have hy : upper y ≠ z := by simp [upper]
  refine ⟨fun h => hy (app_eq_z h).2,fun h => hv (app_eq_z h).2,?_⟩
  intro s
  by_cases hl : wT < succ s
  · right
    have he : head v ∈ summands v := by cases v <;> simp_all [head,summands]
    obtain ⟨w,hw⟩ := h _ he
    exact stable_low p s hy hv (psi_lt_om_iff.mpr hl) (by rw [hw]; exact psi_lt_om_iff.mpr hl)
  have hh : ¬ upper y < Om (succ s) := fun h => hl (psi_lt_om_iff.mp h)
  left
  refine ⟨by_contra (fun hz => hl (low_of_loP ho hz)),?_⟩
  apply split_snd_z_of_ge
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact fun h => hh (lt_of_le_of_lt (summand_ge_of_app ho hq) h)
  obtain ⟨w,rfl⟩ := h q hq
  exact fun h => hl (psi_lt_om_iff.mp h)


theorem box_step (A : Mat) (d r : Nat) (ht : Tree M x)
    (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (A ++ box d r M) n = A ++ many (box d r (expand M 1)) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hh := (Badge.ground (ht.child hm 1).1 (d+1)).shape
  rw [many,box,box,← repeat_tag (r := r) A (fun hi => hh.lower hi)]
  conv_lhs => rw [he]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

def repeated (M : Mat) (x : T) (n : Nat) : Cargo := List.replicate n (M,x)

theorem repeated_weight (M : Mat) (x : T) (n : Nat) :
    weight (repeated M x n) = mulT (upper x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change weight ((M,x)::repeated M x n) = _
    rw [weight,ih];rfl

theorem repeated_row (d r : Nat) (M : Mat) (x : T) (n : Nat) :
    row d r (repeated M x n) = many (box d r M) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change row d r ((M,x)::repeated M x n) = _
    rw [row_cons,ih]
    simp [many,List.range_succ_eq_map,List.flatMap_map]

theorem repeated_sound (ht : Tree M x) (n : Nat) : Sound (repeated M x n) := by
  intro p hp
  obtain rfl := (List.mem_replicate.mp hp).2
  exact ht

theorem Bundle.more (h : Bundle L) (ht : Tree M x) (ho : isOT (app (weight L) (upper x)) = true) :
    Bundle (L++[(M,x)]) := by
  refine ⟨?_,by rw [weight_snoc];exact ho⟩
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact h.sound _ hp
  rw [List.mem_singleton.mp hp];exact ht

theorem add_box (h : Bundle L) (ht : Tree M x) (d r : Nat)
    (ho : isOT (app (weight L) (upper x)) = true) :
    Run g (idx r) d (row d (r+1) L ++ box d (r+1) M)
      (app (weight L) (upper x)) (app (weight L) (upper x)) := by
  rw [← row_snoc _ _ _ _ x,← weight_snoc _ M]
  exact .mark (h.more ht ho)

theorem Bundle.more_copies (h : Bundle L) (ht : Tree M x) (n : Nat)
    (ho : isOT (app (weight L) (mulT (upper x) n)) = true) :
    Bundle (L++repeated M x n) := by
  refine ⟨?_,by rw [weight_app,repeated_weight];exact ho⟩
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact h.sound _ hp
  exact repeated_sound ht n _ hp

theorem add_boxes (h : Bundle L) (ht : Tree M x) (d r n : Nat)
    (ho : isOT (app (weight L) (mulT (upper x) n)) = true) :
    Run g (idx r) d (row d (r+1) L ++ many (box d (r+1) M) n)
      (app (weight L) (mulT (upper x) n)) (app (weight L) (mulT (upper x) n)) := by
  have hh := Run.mark (g := g) (r := r) (d := d) (h.more_copies ht n ho)
  rw [weight_app,repeated_weight,row_app,repeated_row] at hh
  exact hh

theorem upper_succ (b y : T) : SuccPath (app b (upper (app y one))) :=
  SuccPath.append _ (.base (fun he => (show one ≠ z by decide) (app_eq_z he).2) (isSucc_succ _))

theorem upper_fs (b y : T) (n : Nat) :
    fs (app b (upper (app y one))) (natT n) = app b (mulT (upper y) n) := by
  rw [fs_app _ (by simp [upper]),upper,fs_succ_arg];rfl

theorem upper_limit (b : T) (hc : cof x = .omega) :
    cof (app b (upper x)) = .omega ∧ ∀ n,
      fs (app b (upper x)) (natT n) = app b (upper (fs x (natT n))) := by
  rw [cof_app _ (by simp [upper])]
  refine ⟨(omega_psi _ hc 0).1,fun n => ?_⟩
  rw [fs_app _ (by simp [upper]),upper,(omega_psi _ hc _).2];rfl

#print axioms box_step
#print axioms add_boxes
end Ytosk.Inverse.Mountain

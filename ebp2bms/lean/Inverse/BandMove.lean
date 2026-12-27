import Inverse.SuccUnion

/-! # The same replacement works in the original and repeated markers -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}


def internal (Q : Mat) := entry Q 2 (Q.length-1) = 0

theorem replicate_band (A : Mat) (d r : Nat) (ht : Stack.Tree M x) (n : Nat) :
    expand (A ++ (d,r,1)::liftBy (d+1) M ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,r,1)::liftBy (d+1) M) := by
  let L := liftBy (d+1) M
  have hw : Woods.Word (d+1) L x := .ground ht
  let R := A ++ (d,r,1)::L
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
      have hv : col R A.length = (d,r,1) := Blocks.col_right _ ((d,r,1)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,r,1)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    exact hw.bound _ (by simp; omega) hi'
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,r,1)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,r,1)::L).length 0 0 j = (d,r,1)::L :=
    Woods.same_copy A _ _ j
  simp only [hd,L]

theorem change_tail (h : Placed 0 L) (hi : internal (tailBlock j L)) (n : Nat) :
    ∃ K, Placed 0 K ∧ unit K < unit L ∧
      ∀ A, expand (A ++ tailBlock j L) n = A ++ tailBlock j K := by
  induction L using List.reverseRecOn with
  | nil => exact (by simp [internal,tailBlock,band,entry] at hi)
  | append_singleton L q =>
    obtain ⟨M,x⟩ := q
    have ht : Stack.Tree M x := h.1 _ (List.mem_append_right _ List.mem_cons_self)
    have hx : Small 0 x := ⟨ht.data.2.2.ot,h.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
    have hp : Placed 0 L := ⟨fun p hu => h.1 _ (List.mem_append_left _ hu),
      fun p hu => h.2 _ (List.mem_append_left _ hu)⟩
    let d := j*2+2
    have htail (R : List (Mat × T)) :
        tailBlock j (L ++ R) = tailBlock j L ++ band d (j+1) R := by simp [tailBlock,band,d]
    have hs (B : Mat) (y : T) :
        tailBlock j (L ++ [(B,y)]) = tailBlock j L ++ (d,j+1,1)::liftBy (d+1) B := by
      rw [htail,lift_shift];simp [band]
    have hn : M ≠ [] := by
      rintro rfl
      rw [internal,hs,lift_shift] at hi
      simp only [TRIO.shiftr01,List.map_nil,List.length_append,List.length_singleton,Nat.add_sub_cancel] at hi
      have hc : col (tailBlock j L ++ [(d,j+1,1)]) (tailBlock j L).length = (d,j+1,1) :=
        Blocks.col_right _ _ 0
      rw [e2_of_col hc] at hi;contradiction
    have harg (B : Mat) (y : T) (ho : isOT y = true) :
        arg (L ++ [(B,y)]) = add (arg L) (omega y) := by
      rw [arg,List.map_append,List.map_singleton,argument_snoc hp.arg_small.1.ot ho];rfl
    by_cases hz : col M (M.length-1) = (0,0,0)
    · obtain ⟨ht',hl⟩ := ht.child hn 1
      have hy : Small 0 (evaluate (expand M 1)) := ⟨ht'.data.2.2.ot,hl.trans hx.bound⟩
      have hk := hp.copies ht' hy n
      refine ⟨_,hk,omega_lt_omega hk.arg_small.1.ot h.arg_small.1.ot ?_,?_⟩
      · rw [arg_copies hp hy,harg _ _ hx.ot,successor ht hn hz]
        obtain ⟨a,b,ha,hb⟩ := omega_succ_form hy.ot
        have ho := hx.power.ot
        rw [successor ht hn hz,hb] at ho
        rw [ha,hb,← fs_succ_arg]
        exact Ytosk.add_lt_add_left _ (fs_ot_lt ho ⟨isOT_natT _,by rw [cof_succ_arg];exact ⟨_,rfl⟩⟩).2
      intro A
      have := List.length_pos_iff.mpr hn
      have hc : M[M.length-1] = (0,0,0) := by
        simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
      have hd : M = expand M 1 ++ [(0,0,0)] := by
        rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
      rw [hs,htail,← List.append_assoc,← List.append_assoc]
      convert replicate_band (A ++ tailBlock j L) d (j+1) ht' n using 1
      · conv_lhs => rw [hd]
        simp [lift_shift,TRIO.shiftr01,List.append_assoc]
      simp [band,lift_shift,List.flatMap_def]
    obtain ⟨ht',hl⟩ := ht.child hn n
    have hy : Small 0 (evaluate (expand M n)) := ⟨ht'.data.2.2.ot,hl.trans hx.bound⟩
    have hk : Placed 0 (L ++ [(expand M n,evaluate (expand M n))]) := hp.copies ht' hy 1
    refine ⟨_,hk,omega_lt_omega hk.arg_small.1.ot h.arg_small.1.ot ?_,?_⟩
    · rw [harg _ _ hy.ot,harg _ _ hx.ot]
      exact Ytosk.add_lt_add_left _ (omega_lt_omega hy.ot hx.ot hl)
    intro A
    rw [hs,hs]
    have hv := (Woods.move d (A ++ tailBlock j L ++ [(d,j+1,1)]) (M := M) (Peel.move ht.cut.last hn hz) n).2
    simp only [List.append_assoc,List.singleton_append] at hv
    exact hv


theorem Frame.uniform (h : Frame M j a s d r Q) (hi : internal Q) (k : Nat) :
    ∃ R, ∀ A, expand (A ++ Q) k = A ++ R := by
  induction h with
  | last _ _ hd =>
    obtain ⟨_,_,_,he⟩ := change_tail hd hi k
    exact ⟨_,he⟩
  | cons _ _ ih => exact ih hi

theorem Frame.change (h : Frame M j a s d r Q) (hi : internal Q) (ha : isOT a = true) (k : Nat) :
    ∃ x, isOT x = true ∧ x < s ∧ Reads (expand M k) (j*2) j a x ∧
      ∀ n, Twin (expand (M ++ rail d r (n+1) ++ Q) k) j a s (tower s (Om x) n) := by
  induction h with
  | @last L j a hd =>
    obtain ⟨K,hk,hlt,he⟩ := change_tail hd hi k
    have hm : expand (block j L) k = block j K := by
      rw [part_eq,part_eq]
      exact he [(j*2,j,0)]
    refine ⟨_,isOT_add ha (single hk).1,Ytosk.add_lt_add_left _ hlt,hm.symm ▸ alone hk j a,?_⟩
    intro n
    rw [he];exact Twin.mixed hd hk a j n
  | @cons N Q j d r L a s hd h ih =>
    obtain ⟨x,ho,hl,hr,ht⟩ := ih hi (isOT_add ha (single hd).1)
    obtain ⟨R,he⟩ := h.uniform hi k
    obtain ⟨B,_,hb,_⟩ := h.end_col
    rw [hb,he] at hr
    refine ⟨_,ho,hl,?_,?_⟩
    · rw [hb,← List.append_assoc,he,List.append_assoc]
      exact hr.block_cons hd
    intro n
    specialize ht n
    rw [he] at ht ⊢
    simpa only [List.append_assoc] using ht.cons hd

#print axioms Frame.change
end Ytosk.Inverse.Index

import Inverse.Junction

/-! # Consecutive marker children of a finite-index node -/
namespace Ytosk.Inverse.Mountain
open T Forest Graft Groups Levels
open Badge (Layout Reading Floor)
open Woods (list mem sorted)
variable {P A N M L R : Mat} {d r i j p n s : Nat} {x y a b c : T} {ρ : Valn}

def tags (d r n : Nat) : Mat := List.replicate n (d,r+1,1)
@[simp] theorem tags_len (d r n : Nat) : (tags d r n).length = n := List.length_replicate
theorem tags_next (d r n : Nat) : tags d r (n+1) = (d,r+1,1)::tags d r n :=
  List.replicate_succ

theorem tags_floor (h : Layout d L) (r n : Nat) : Floor d (tags d r n ++ L) := by
  induction n with
  | zero => exact h.lower
  | succ n ih =>
    rw [tags_next,List.cons_append]
    intro i hi
    cases i with
    | zero => exact le_rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

def Prev (N : Mat) (p j : Nat) := ∀ k, j = k+1 → k = p ∨ entry N 2 k = 1

theorem tag_value (hi : j < N.length) (he : col N p = (d,r,0))
    (hj : col N j = (d+1,r+1,1)) (hp : Seat N p (d+1) j)
    (hn : j+1 < N.length → entry N 0 (j+1) ≤ d+1) (hprev : Prev N p j)
    (hc : Cons N ρ) (hv : ρ.v p = natT r) : cnt N ρ p j = Lift.W := by
  have hpar : par N 1 j = some p := by
    rw [par,hp.parent (e0_of_col hj),climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hj];omega)]
  have hh : children N j = [] := by
    apply children_eq_of (by simp)
    intro k; simp only [List.not_mem_nil,iff_false]
    rintro ⟨hl,hw⟩
    obtain ⟨hj',ha,hh⟩ := (par0_spec _).mp hw
    rw [e0_of_col hj] at ha
    have := hn (by omega)
    rcases show k = j+1 ∨ j+1 < k by omega with rfl|ht
    · omega
    have := hh (j+1) (by omega) ht;omega
  have hu : isUpg N j ≠ true := by
    simp only [ne_eq,isUpg,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨k,hk,hu⟩
    obtain ⟨_,_,_,he',hh'⟩ := upg_spec hu
    rcases hh' with hh'|⟨ha,hl⟩
    · rcases hprev _ hh' with rfl|ht
      · have := e1_of_col he'
        rw [e1_of_col hj,e1_of_col he] at this;omega
      rw [upg,if_pos (.inr (.inl ht))] at hu;contradiction
    obtain ⟨q,hq,ha'⟩ := anc0_child ha hl.ne
    have hm : q ∈ children N j := mem_children_iff.mpr ⟨ha'.le.trans_lt hk,hq⟩
    rw [hh] at hm;contradiction
  obtain ⟨ho,hv'⟩ := hc _ hi
  rw [vRhs,e1_of_col hj,e2_of_col hj,if_neg (by omega),if_neg (by decide),hpar,vOpt,hv,hh] at hv'
  rw [cnt,if_neg (by rw [hj,bump,e1_of_col he];simp),if_neg (fun h => hu h.1),
    ho,oRhs,hv',hh];cases r <;> rfl

theorem tail_tag (h : Window N d i ((d,r,1)::L)) :
    Window N d (i+1) L := by
  have hl := h.size
  have he := h.pre
  have hn := h.next
  rw [List.length_cons,show i+(L.length+1) = i+1+L.length by omega] at hl he hn
  have hh : (N.take i).length = i := by simp [show i ≤ N.length by omega]
  have h1 : N.take (i+1) = N.take i ++ [(d,r,1)] := by
    have hx := front (A := N.take i ++ [(d,r,1)]) (M := L) (N := N)
      (by rw [List.length_append,List.length_append,hh,List.length_singleton,he]; simp)
    simpa only [List.length_append,hh,List.length_singleton] using hx
  exact ⟨hl,by rw [he,h1];simp,hn⟩

theorem tag_list (h : Reading (d+1) L x)
    (hw : Window N (d+1) i (tags (d+1) r n ++ L))
    (hp : Seat N p (d+1) i) (he : col N p = (d,r,0)) (hprev : Prev N p i)
    (hs : SInvX N) (hc : Cons N ρ) (hf : FinitePath N ρ p) :
    (list N p i (i+(tags (d+1) r n ++ L).length)).map (cnt N ρ p) =
      summands (app (pile n) x) ∧
    ∀ j k, i ≤ j → j < i+(tags (d+1) r n ++ L).length → upg N j = some k → i ≤ k := by
  induction n generalizing i with
  | zero => exact h.read hw hp hs hc hf
  | succ n ih =>
    rw [tags_next,List.cons_append] at hw ⊢
    let R := tags (d+1) r n ++ L
    have hl := hw.size
    rw [List.length_cons] at hl
    have hj : col N i = (d+1,r+1,1) := hw.col_at (by simp : 0 < ((d+1,r+1,1)::R).length)
    have ht := tail_tag hw
    have ha := hp.advance (show i+1 ≤ N.length by omega) (by omega) (by
      intro k hk hk'
      obtain rfl : k = i := by omega
      exact (e0_of_col hj).symm.le)
    obtain ⟨hu,hv⟩ := ih ht ha (fun k he => .inr (Nat.succ.inj he ▸ e2_of_col hj))
    have hn : i+1 < N.length → entry N 0 (i+1) ≤ d+1 := by
      intro hi
      cases n with
      | zero =>
        change Window N (d+1) (i+1) L at ht
        by_cases h0 : L = []
        · subst L; exact (ht.next hi).1.le
        exact (e0_of_col (ht.col_at (List.length_pos_iff.mpr h0))).trans (h.shape.head h0).1 |>.le
      | succ n =>
        exact (e0_of_col (ht.col_at (show 0 < (tags (d+1) r (n+1) ++ L).length by simp))).le
    have hx : list N p i (i+1+R.length) = i :: list N p (i+1) (i+1+R.length) := by
      apply eq_of_sorted_mem _ _ (sorted ..)
      · exact List.pairwise_cons.mpr ⟨fun j hj => (mem.mp hj).2.1,sorted ..⟩
      intro j
      rw [List.mem_cons,mem,mem]
      constructor
      · rintro ⟨hj',hj,hb⟩
        exact hj.eq_or_lt.elim (fun he => .inl he.symm) (fun h => .inr ⟨hj',h,hb⟩)
      rintro (rfl|⟨hj',hh,hj⟩)
      · exact ⟨⟨by omega,hp.parent (e0_of_col hj)⟩,le_rfl,by omega⟩
      exact ⟨hj',by omega,hj⟩
    rw [List.length_cons,show i+(R.length+1) = i+1+R.length by omega,hx,List.map_cons,hu,
      tag_value (by omega) he hj hp hn hprev hc (by rw [hf _ (.refl _),e1_of_col he])]
    refine ⟨rfl,?_⟩
    intro j k hj' hh hu'
    rcases hj'.eq_or_lt with rfl|ht
    · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
    exact Nat.le_of_lt (hv _ _ ht hh hu')

#print axioms tag_list
end Ytosk.Inverse.Mountain

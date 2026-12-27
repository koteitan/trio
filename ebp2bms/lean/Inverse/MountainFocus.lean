import Inverse.LoadStep
/-! # All possible endings of a marked finite-index node -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
variable {a x y v b w u t p q μ η : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {g : T}
open Badge (Layout Reading Floor Located marked)

open Normal (omega_pos stable_ground state state_succ)

structure Changing (g : T) (a : T) (d : Nat) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  stable : ∀ n, Stable y (fs y (natT (n+1)))
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+1))) →
    Body g a d (A ++ liftBy e N) (fs y (natT (n+1)))

theorem Run.change (h : Run g a d L w b) (hd : 0 < d) (ht : Tree M x) (hc : cof x = .omega)
    (ho : isOT (app w x) = true) : Changing g a d L d x (app b x) := by
  have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
  have hl := val_lt_Om1 (Tower.val ht)
  refine ⟨hd,by rw [cof_app _ hn,hc],?_,?_⟩
  · intro n
    rw [fs_app _ hn]
    exact stable_ground b hn (omega_pos hc n) hl ((omega_ot ht.data.2.2.ot hc _).2.trans hl)
  intro n N hg
  rw [fs_app _ hn]
  refine ⟨L,w,b,N,_,rfl,rfl,h,hg,?_⟩
  rw [← fs_app _ hn]
  exact (omega_ot ho (by rw [cof_app _ hn,hc]) _).1

theorem Changing.up (hp : Run g a d L w b) (h : Changing g (idx r) (d+1) A e x y)
    (hf : Link a w b r y) : Changing g a d (L ++ block r d A) e x (feed a b r y) := by
  have hh (n : Nat) := hf.omega h.limit (h.stable n)
  refine ⟨h.pos,(hh 0).1,?_,?_⟩
  · intro n; rw [(hh n).2.2.1]; exact (hh n).2.2.2
  intro n N hg
  rw [(hh n).2.2.1,List.append_assoc,block,List.cons_append]
  exact (hp.join (h.move n hg) (hh n).2.1).body

theorem Run.repeat (hp : Run g a d L x b) (h : Body g (idx r) (d+1) R y)
    (hf : Link a x b r (app y one)) (n : Nat) :
    Run g a d (L ++ many (block r d R) n) (app x (mulT (node r y) n)) (state a b r y n) := by
  induction n with
  | zero => simpa [many,mulT,state]
  | succ n ih =>
    have he : many (block r d R) (n+1) = many (block r d R) n ++ block r d R := by
      simp [many,List.range_succ]
    rw [he,← List.append_assoc,mulT_succ',← app_assoc,state_succ]
    exact ih.join h (hf.each n)

/-- The bottom successor duplicates the entire last positive-index node. -/
def Tip (g : T) (r d : Nat) (R : Mat) (y : T) : Prop :=
  ∃ L v, y = app v one ∧ Body g (idx r) (d+1) L v ∧
    ∀ P n, expand (P ++ block r d R) n = P ++ many (block r d L) n

theorem Run.tip (h : Run g (idx r) (d+1) R w u) (ht : Tree M x)
    (ho : isOT (app w x) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) :
    Tip g r d (R ++ Groups.liftBy (d+1) M) (app u x) := by
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc] at ho ⊢
  refine ⟨_,_,rfl,⟨R,w,u,_,_,rfl,rfl,h,(ht.child hm 1).1,isOT_app_left ho⟩,?_⟩
  intro P n
  have hh := h.read.1 (Badge.ground (ht.child hm 1).1 _) (isOT_app_left ho)
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  rw [many,block,block,← Badge.repeat_at (r := r) P hh.floor]
  conv_lhs => rw [he]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

def Repeating (g : T) (a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  SuccPath y ∧ ∀ n, ∃ j R, (j = n+1 ∨ j = n+2) ∧
    Body g a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, expand (P++M) (n+2) = P++R

theorem Tip.up (hp : Run g a d L x b) (h : Tip g r d R y) (hf : Link a x b r y) :
    Repeating g a d (L ++ block r d R) (feed a b r y) := by
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  refine ⟨SuccPath.step hf.child (.base (fun he => (show one ≠ z by decide) (app_eq_z he).2) (isSucc_succ _)),?_⟩
  intro n
  obtain ⟨j,hj,hh,hs⟩ := hf.state_stable n
  refine ⟨j,L++many (block r d Q) (n+2),hj,?_,by rw [hh];exact hs,?_⟩
  · rw [hh];exact (hp.repeat hv hf _).body
  intro P;rw [← List.append_assoc,he,List.append_assoc]

theorem Repeating.up (hp : Run g a d L x b) (h : Repeating g (idx r) (d+1) R y)
    (hf : Link a x b r y) : Repeating g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, (j = n+1 ∨ j = n+2) ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, expand (P++(L ++ block r d R)) (n+2) = P++Q := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.2 n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.1.cof hs
    refine ⟨j+1,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
      by rw [hh];exact hs',?_⟩
    intro P
    have hh := he (P ++ L ++ [(d,r+1,0)])
    rw [List.append_assoc,List.append_assoc,List.singleton_append,List.append_assoc,List.append_assoc,List.singleton_append] at hh
    exact hh
  refine ⟨SuccPath.step hf.child (.arg h.1.ne_z' h.1.not_succ h.1),?_⟩
  intro n
  obtain ⟨j,Q,hj,_,hh⟩ := step n
  exact ⟨j,Q,hj,hh⟩

theorem box_change {S : Cargo} (h : Bundle S) (hc : cof x = .omega)
    (ho : isOT (app (weight S) (upper x)) = true) :
    Changing g (idx s) d (row d (s+1) S ++ [(d,s+2,1)]) (d+1) x (app (weight S) (upper x)) := by
  obtain ⟨hh,he⟩ := upper_limit (weight S) hc
  refine ⟨by omega,hh,?_,?_⟩
  · intro n
    rw [he]
    exact stable_upper _ (by simp [upper]) (fun _ h => ⟨_,List.mem_singleton.mp h⟩) ho
  intro n N hv
  rw [he,List.append_assoc]
  have hx := (omega_ot ho hh (n+1)).1
  rw [he] at hx
  exact (add_box h hv d s hx).body

theorem box_repeat {S : Cargo} (h : Bundle S) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (ho : isOT (app (weight S) (upper x)) = true) :
    Repeating g (idx s) d (row d (s+1) S ++ box d (s+1) M) (app (weight S) (upper x)) := by
  have he := Groups.successor ht hm hz
  rw [he] at ho ⊢
  have hh := upper_succ (weight S) (evaluate (expand M 1))
  refine ⟨hh,?_⟩
  intro n
  have hx := (omega_ot ho hh.cof (n+2)).1
  rw [upper_fs] at hx
  refine ⟨n+2,_,.inr rfl,by rw [upper_fs];exact (add_boxes h (ht.child hm 1).1 d s (n+2) hx).body,?_,?_⟩
  · rw [upper_fs]
    apply stable_upper _ _ _ ho
    · simp [mulT,upper]
    intro q hq;exact ⟨_,summands_mulT ⟨_,_,rfl⟩ _ _ hq⟩
  intro P;rw [← List.append_assoc,box_step _ _ _ ht hm hz,List.append_assoc]

inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | tag {S : Cargo} : Bundle S → Ending g s d (row (d+1) (s+1) S ++ [(d+1,s+2,1)]) (app (weight S) Lift.W)
  | wall {M : Mat} {y : T} : Wall g (idx s) (d+1) M y → Ending g s d M y
  | empty : Ending g s d [] z
  | branch {k e : Nat} {A : Mat} {y : T} : Branch g k (idx s) (d+1) A e y → k < s+1 →
      Ending g s d (A ++ [(e,k+1,0)]) y
  | active {M : Mat} {y : T} : Active g s d (block s d M) y → Ending g s d M y
  | changing {A M : Mat} {e : Nat} {x y : T} : Changing g (idx s) (d+1) A e x y → Tree M x → M ≠ [] →
      col M (M.length-1) ≠ (0,0,0) → Ending g s d (A ++ liftBy e M) y
  | tip {M : Mat} {y : T} : Tip g s d M y → Ending g s d M y
  | repeating {M : Mat} {y : T} : Repeating g (idx s) (d+1) M y → Ending g s d M y

theorem mark_ending {S : Cargo} (h : Bundle S) :
    Ending g s d (row (d+1) (s+1) S) (weight S) := by
  induction S using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton S m _ =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := h.sound _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ot
    rw [weight_snoc] at ho
    rw [row_snoc,weight_snoc]
    by_cases hm : M = []
    · subst M
      have hx : x = z := by rw [← ht.eval];rfl
      rw [hx,box,lift_nil];exact .tag h.left
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact .repeating (box_repeat h.left ht hm hz ho)
    rw [box,← List.singleton_append,← List.append_assoc]
    exact .changing (box_change h.left (Tower.limit_cof ht hm hz).2 ho) ht hm hz

theorem Branch.ending (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) :
    Ending g s d (A ++ [(e,k+1,0)]) y := by
  rcases (h.level hs).eq_or_lt with rfl|hh
  · exact .active h.active
  exact .branch h hh

theorem Body.focus (h : Body g (idx s) (d+1) M y) (hs : standard (P ++ block s d M)) :
    Ending g s d M y := by
  induction M using (measure List.length).wf.induction generalizing P d s y with
  | h M ih =>
    obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,ho⟩ := h
    by_cases hm : N = []
    · subst N
      have hv : v = z := by rw [← ht.eval];rfl
      rw [hv,app_z_right,lift_nil,List.append_nil]
      rw [lift_nil,List.append_nil] at hs
      generalize he : idx s = a at hr
      cases hr with
      | root => simp [idx,natT] at he
      | @mark r d' S hb =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact mark_ending hb
      | nil => exact .empty
      | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
        subst a
        let Q := R ++ liftBy (d+1+1) M
        have hh : Body g (idx r) (d+1+1) Q (app u v) := ⟨_,_,_,_,_,rfl,rfl,hg,ht,hot⟩
        have hn : standard ((P ++ block s d L) ++ block r (d+1) Q) := by
          simpa [block,Q] using hs
        have hu := ih Q (by change Q.length < ((L ++ (d+1,r+1,0)::Q) ++ liftBy (d+1) []).length; simp; omega) hh hn
        change Ending g s d (L ++ block r (d+1) Q) (feed (idx s) b r (app u v))
        generalize hy : app u v = y' at hu hf ⊢
        clear hh hn
        unfold Q at hu ⊢
        generalize R ++ liftBy (d+1+1) M = Z at hu hs ⊢
        cases hu with
        | tag ht => exact .wall (ht.wall hp hf)
        | wall hh => exact .wall (hh.up hp hf)
        | empty =>
          rw [hf.leaf]
          exact (Branch.leaf hp hf).ending hs
        | @branch k e A y' hb hk =>
          have h' := Branch.up hp hb (Strip.mono hk) hf
          rw [block,← List.cons_append,← List.append_assoc]
          apply h'.ending
          simpa [block,List.append_assoc] using hs
        | active ha => exact .active (ha.up hp hf)
        | changing hc ht hm hz =>
          rw [block,← List.cons_append,← List.append_assoc]
          exact .changing (hc.up hp hf) ht hm hz
        | tip htip => exact .repeating (htip.up hp hf)
        | repeating he => exact .repeating (he.up hp hf)
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact .tip (hr.tip ht ho hm hz)
    exact .changing (hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 ho) ht hm hz

#print axioms Body.focus
end Ytosk.Inverse.Mountain

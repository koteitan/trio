import Inverse.FanCrest

namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Nested (upper_mono app_lt)
open Deep (nat_lt)


open Deep (upper_step)
open Mountain (upper_limit stable_upper repeated repeated_weight repeated_row upper_succ upper_fs repeat_tag)
open Normal (omega_pos stable_ground state state_succ)

structure Changing (g : T) (a : T) (d : Nat) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  stable : ∀ n, Stable y (fs y (natT (n+2)))
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+2))) →
    Body g a d (A ++ liftBy e N) (fs y (natT (n+2)))

theorem Run.change (h : Run g a d L w b) (hd : 0 < d) (ht : Tree M x) (hc : cof x = .omega)
    (ho : isOT (app w x) = true) : Changing g a d L d x (app b x) := by
  have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
  have hl := val_lt_Om1 (Tower.val ht)
  refine ⟨hd,by rw [cof_app _ hn,hc],?_,?_⟩
  · intro n
    rw [fs_app _ hn]
    exact stable_ground b hn (omega_pos hc (n+1)) hl ((omega_ot ht.data.2.2.ot hc _).2.trans hl)
  intro n N hg
  rw [fs_app _ hn]
  refine .mk h hg ?_
  rw [← fs_app _ hn]
  exact (omega_ot ho (by rw [cof_app _ hn,hc]) _).1

theorem Changing.up (hp : Run g a d L w b) (h : Changing g (idx r) (d+1) A e x y)
    (hf : Edge a w b r y) : Changing g a d (L ++ block r d A) e x (feed a b r y) := by
  have hh (n : Nat) := hf.omega h.limit (h.stable n) (by omega)
  refine ⟨h.pos,(hh 0).1,?_,?_⟩
  · intro n; rw [(hh n).2.2.1]; exact (hh n).2.2.2
  intro n N hg
  rw [(hh n).2.2.1,List.append_assoc,block,List.cons_append]
  exact (hp.join (h.move n hg) (hh n).2.1).body

theorem Run.repeat (hp : Run g a d L x b) (h : Body g (idx r) (d+1) R y)
    (hf : Edge a x b r (app y one)) (n : Nat) :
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
  refine ⟨_,_,rfl,Body.mk h (ht.child hm 1).1 (isOT_app_left ho),?_⟩
  intro P n
  have hh := h.read.1 (ground (ht.child hm 1).1 _) (isOT_app_left ho)
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  rw [many,block,block,← Badge.repeat_at (r := r) P hh.floor]
  conv_lhs => rw [he]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

def Repeating (g : T) (a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  SuccPath y ∧ ∀ n, ∃ j R, (j = n+2 ∨ j = n+3) ∧
    Body g a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, expand (P++M) (n+3) = P++R

theorem Tip.up (hp : Run g a d L x b) (h : Tip g r d R y) (hf : Edge a x b r y) :
    Repeating g a d (L ++ block r d R) (feed a b r y) := by
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  refine ⟨SuccPath.step hf.child (.base (fun he => (show one ≠ z by decide) (app_eq_z he).2) (isSucc_succ _)),?_⟩
  intro n
  obtain ⟨j,hj,hh,hs⟩ := hf.state_stable (n+1)
  refine ⟨j,L++many (block r d Q) (n+3),hj,?_,by rw [hh];exact hs,?_⟩
  · rw [hh];exact (hp.repeat hv hf _).body
  intro P;rw [← List.append_assoc,he,List.append_assoc]

theorem Repeating.up (hp : Run g a d L x b) (h : Repeating g (idx r) (d+1) R y)
    (hf : Edge a x b r y) : Repeating g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, (j = n+2 ∨ j = n+3) ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, expand (P++(L ++ block r d R)) (n+3) = P++Q := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.2 n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.1.cof hs (by omega)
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


theorem Changing.tag (hs : Bundle g m s S) (h : Changing g wT (d+2) A e x y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Changing g (idx s) (d+1) (enclose s d m S A) e x (app (cost m S) (upper y)) := by
  have hh := upper_limit (cost m S) h.limit
  refine ⟨h.pos,hh.1,?_,?_⟩
  · intro n
    rw [hh.2];exact (upper_step h.limit ho _).2
  intro n N hg
  rw [hh.2,enclose,List.append_assoc,List.cons_append]
  exact hs.enclose (h.move n hg) ((omega_ot (isOT_arg (isOT_app_right ho)) h.limit (n+2)).2.trans hl) (upper_step h.limit ho _).1 (omega_pos h.limit _)

theorem Repeating.tag (hs : Bundle g m s S) (h : Repeating g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Repeating g (idx s) (d+1) (enclose s d m S M) (app (cost m S) (upper y)) := by
  have hh := upper_limit (cost m S) h.1.cof
  refine ⟨SuccPath.append _ (.arg h.1.ne_z' h.1.not_succ h.1),?_⟩
  intro n
  obtain ⟨j,R,hj,hr,_,he⟩ := h.2 n
  refine ⟨j,enclose s d m S R,hj,?_⟩
  rw [hh.2]
  obtain ⟨ht,hu⟩ := upper_step h.1.cof ho j
  refine ⟨hs.enclose hr ((omega_ot (isOT_arg (isOT_app_right ho)) h.1.cof j).2.trans hl) ht (Fan.pos h.1.cof (by omega)),hu,?_⟩
  intro P
  rw [through P d s m S M,through P d s m S R]
  exact he _

theorem Bundle.repeat (h : Bundle g m r S) (ht : Body g wT (d+1) M x) (hl : x < bound m r) (n : Nat) (hn : 0 < n)
    (ho : isOT (app (cost m S) (mulT (upper x) n)) = true) (hh : allowed m S ∨ x ≠ z) :
    Body g (idx r) d (train d (r+1) m S ++ many ((d,r+2,1)::M) n)
      (app (cost m S) (mulT (upper x) n)) := by
  have hb : Bundle g m r (S++repeated (shift (d+1) 0 M) x n) := by
    refine bundle ?_ ?_ (by rw [cost_app,repeated_weight];exact ho) ?_
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact h.carry _ hp
      obtain rfl := (List.mem_replicate.mp hp).2
      exact ht.move 0
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact h.small _ hp
      obtain rfl := (List.mem_replicate.mp hp).2
      exact hl
    rcases h.first with he|hf
    · exact .inl he
    by_cases hm : m = 0
    · exact .inl hm
    right
    by_cases hs : S = []
    · subst S
      cases n with
      | zero => contradiction
      | succ n =>
        rintro u S he;cases he
        exact fun hz => hh.elim (fun h' => (h'.resolve_left hm) rfl)
          (fun h' => h' ((ht.move 0).sky_empty.mp hz))
    exact hf.extend hs
  have hr := (hb.run (r := r) (d := d) (.inr (by simp [repeated,hn.ne']))).body
  rw [cost_app,repeated_weight,train,Mountain.row_app,repeated_row,box,shift_back ht.floor,
    ← List.append_assoc] at hr
  exact hr

theorem extra (d r m n : Nat) :
    train d (r+1) (m+1) [] ++ many [(d,r+2,1)] (n+1) = face d r m n := by
  have he : box d (r+1) [] = [(d,r+2,1)] := by simp [box,lift_nil]
  rw [← he,← repeated_row _ _ _ z,show repeated [] z (n+1) = Mountain.bare (n+1) from rfl,
    face_train,train,train,show row d (r+1) [] = [] from rfl,List.append_nil]

theorem box_repeat (h : Bundle g m s S) (hp : Run g wT (d+2) L x b) (ht : Tree M y)
    (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (hv : isOT (app x y) = true)
    (hl : app b y < bound m s) (ho : isOT (app (cost m S) (upper (app b y))) = true) :
    Repeating g (idx s) (d+1) (enclose s d m S (L ++ liftBy (d+2) M)) (app (cost m S) (upper (app b y))) := by
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc] at hv ho hl ⊢
  have hh := upper_succ (cost m S) (app b (evaluate (expand M 1)))
  have hg := Body.mk hp (ht.child hm 1).1 (isOT_app_left hv)
  refine ⟨hh,?_⟩
  intro n
  have hx := (omega_ot ho hh.cof (n+3)).1
  rw [upper_fs] at hx
  have hs (j : Nat) : Stable (app (cost m S) (upper (app (app b (evaluate (expand M 1))) one)))
      (fs (app (cost m S) (upper (app (app b (evaluate (expand M 1))) one))) (natT (j+1))) := by
    rw [upper_fs]
    apply stable_upper _ _ _ ho
    · simp [mulT,upper]
    intro q hq;exact ⟨_,summands_mulT ⟨_,_,rfl⟩ _ _ hq⟩
  let Q := train (d+1) (s+1) m S ++ many ((d+1,s+2,1)::(L ++ liftBy (d+2) (expand M 1))) (n+3)
  have he' (P : Mat) : expand (P ++ enclose s d m S (L ++ liftBy (d+2) M)) (n+3) = P ++ Q := by
    have hm' : M = expand M 1 ++ [(0,0,0)] := by
      have := List.length_pos_iff.mpr hm
      have hc : M[M.length-1] = (0,0,0) := by
        simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
      rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
    unfold Q
    rw [enclose,← List.append_assoc,← List.append_assoc,many,
      ← repeat_tag (r := s+1) _ hg.floor]
    conv_lhs => rw [hm']
    simp [lift_shift,TRIO.shiftr01,List.append_assoc]
  
  by_cases hn : allowed m S ∨ app b (evaluate (expand M 1)) ≠ z
  · refine ⟨n+3,Q,.inr rfl,?_,hs _,he'⟩
    rw [upper_fs];exact h.repeat hg ((le_app_self _ _).trans_lt hl) (n+3) (by omega) hx hn
  obtain ⟨ha,hz⟩ := not_or.mp hn
  obtain ⟨hm0,hS⟩ := not_or.mp ha
  obtain rfl := not_not.mp hS
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hv := hg.sky_empty.mpr (not_not.mp hz)
  refine ⟨n+2,Q,.inl rfl,?_,hs _,he'⟩
  unfold Q
  rw [hv,extra,upper_fs,not_not.mp hz,cost_nil]
  have hu := (Run.ridgeCase (g := g) (d := d+1) (r := s) (m := m) (k := n+2)).body
  rw [snow,cost,carry,Mountain.bare_weight] at hu
  exact hu

#print axioms Changing.tag
#print axioms Repeating.tag
#print axioms box_repeat
end Ytosk.Inverse.Fan

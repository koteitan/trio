import Ytosk.V3SubstC
import Inverse.Scope

/-! # Continuity of the subscript across several (211) blocks -/
namespace Ytosk.Inverse.Groups
open T Relation Forest Markers
variable {a b u v x y : T} {k n : Nat} {L : List (Mat × T)}

structure Small (k : Nat) (a : T) : Prop where
  ot : isOT a = true
  bound : a < top k

theorem Small.plus (ha : Small k a) (hb : Small k b) : Small k (add a b) := by
  refine ⟨isOT_add ha.ot hb.ot,?_⟩
  have hh : head (add a b) = head a ∨ head (add a b) = head b := by
    cases a with
    | z => simp
    | psi s u v =>
      cases b with
      | z => simp
      | psi => rw [add_psi_psi]; split <;> simp [head]
  apply lt_of_head_lt
  rcases hh with h|h
  · rw [h]; exact (head_le_self a).trans_lt ha.bound
  rw [h]; exact (head_le_self b).trans_lt hb.bound

theorem Small.power (ha : Small k a) : Small k (omega a) :=
  ⟨isOT_omega ha.ot,Continuity.omega_bound ha.ot ha.bound⟩

theorem Small.shape (ha : Small k a) : ∃ b, omega a = psi z b z :=
  Logarithm.omega_shape ha.ot (Continuity.countable ha.bound)

theorem Small.single (ha : Small k a) : Single (omega a) :=
  ⟨ha.power.ot,by obtain ⟨b,hb⟩ := ha.shape; exact ⟨_,_,hb⟩⟩

theorem Small.positive (ha : Small k a) : z < omega a := by
  obtain ⟨b,hb⟩ := ha.shape; rw [hb]; exact z_lt_psi _ _ _

theorem Small.outer (ha : Small k a) (hp : z < a) : Continuity.Seed k (omega a) :=
  Continuity.seed ha.power.ot (omega_lt_omega (x := z) rfl ha.ot hp) ha.power.bound ha.shape

theorem Small.limit (ha : Small k a) (hp : z < a) : cof (omega a) = .omega := by
  have hh := (ha.outer hp).pos
  rcases cof_of_lt_Om1 _ ha.power.ot (Continuity.countable ha.power.bound) ha.positive.ne' with h|h
  · obtain ⟨b,he⟩ := ha.shape
    have hs := (cof_props _).2 h
    rw [he,isSucc,last,beq_iff_eq] at hs
    exact (hh.ne' (he.trans hs)).elim
  exact h

theorem Small.ones (k : Nat) : Small k one :=
  ⟨isOT_one,(seq_pos k 1).trans (seq_lt_top k 0)⟩

theorem argument_snoc {xs : List T} (ha : isOT (argument xs) = true)
    (hx : isOT x = true) : argument (xs ++ [x]) = add (argument xs) (omega x) := by
  have he := sf_ot (isOT_add ha (isOT_omega hx))
  unfold argument at *
  rw [List.map_append,List.map_singleton,← List.cons_append,sumN_snoc,he]

theorem argument_small {xs : List T} (h : ∀ x ∈ xs, Small k x) :
    Small k (argument xs) ∧ z < argument xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨Small.ones _,z_lt_psi _ _ _⟩
  | append_singleton xs x ih =>
    have hx := h x (by simp)
    obtain ⟨ha,_⟩ := ih (fun _ hu => h _ (by simp [hu]))
    rw [argument_snoc ha.ot hx.ot]
    exact ⟨ha.plus hx.power,hx.positive.trans_le (le_add_left_self hx.power.ot _)⟩

def arg (L : List (Mat × T)) := argument (L.map Prod.snd)

theorem Placed.arg_small (h : Placed k L) : Small k (arg L) ∧ z < arg L := by
  apply argument_small
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact ⟨(h.1 p hp).data.2.2.ot,h.2 p hp⟩

theorem arg_copies {M : Mat} (h : Placed k L) (hx : Small k x) (n : Nat) :
    arg (L ++ List.replicate n (M,x)) = add (arg L) (mulT (omega x) n) := by
  induction n with
  | zero => simp [mulT]
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,arg,List.map_append,List.map_singleton]
    have hh : isOT (arg (L ++ List.replicate n (M,x))) = true := by
      rw [ih]; exact isOT_add h.arg_small.1.ot (isOT_mulT hx.power.ot hx.single.2 _)
    rw [argument_snoc hh hx.ot]
    change add (arg _) (omega x) = _
    rw [ih,add_assoc']
    have he := sumN_replicate hx.single (n+1)
    rw [List.replicate_succ',sumN_snoc,sumN_replicate hx.single,
      sf_ot (isOT_add (isOT_mulT hx.power.ot hx.single.2 _) hx.power.ot)] at he
    rw [he]

def node (k : Nat) (a v : T) := F k (omega (add a v))

theorem node_ot (ha : Small k a) (hv : Small k v) (hp : z < v) :
    isOT (node k a v) = true :=
  ((ha.plus hv).outer (hp.trans_le (le_add_left_self hv.ot _))).outer

theorem node_lt (ha : Small k a) (hu : Small k u) (hv : Small k v) (hl : u < v) :
    node k a u < node k a v :=
  F_lt k (omega_lt_omega (ha.plus hu).ot (ha.plus hv).ot (Ytosk.add_lt_add_left _ hl))

theorem threshold (ha : Small k a) (hp : z < v)
    (hy : isOT y = true) (hl : y < add a v) :
    ∃ b, isOT b = true ∧ b < v ∧ ∀ w, b < w → y < add a w := by
  rcases lt_or_ge y a with hh|hh
  · refine ⟨z,rfl,hp,fun w hw => ?_⟩
    have ht := Ytosk.add_lt_add_left a hw
    rw [add_z_right] at ht; exact hh.trans ht
  have he := add_sub_cancel' ha.ot hy hh
  refine ⟨sub y a,isOT_sub_sfx hy _,?_,fun w hw => ?_⟩
  · by_contra! hn
    have hh' := Ytosk.add_le_add_left a hn
    rw [he] at hh'; exact hl.not_ge hh'
  have hh' := Ytosk.add_lt_add_left a hw
  rw [he] at hh'; exact hh'

theorem node_cofinal (ha : Small k a) (hv : Small k v) (hp : z < v) (i : Nat) :
    ∃ b, isOT b = true ∧ b < v ∧ ∀ w, Small k w → b < w →
      fs (node k a v) (natT i) < node k a w := by
  have hs := ha.plus hv
  have hp' := hp.trans_le (le_add_left_self hv.ot a)
  have hc := hs.limit hp'
  have hf := fs_ot_lt hs.power.ot ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  obtain ⟨y,hy,hb,he⟩ := Continuity.threshold hs.ot hs.bound hp' hf.1 hf.2
  obtain ⟨b,ho,hl,hh⟩ := threshold ha hp hy hb
  refine ⟨b,ho,hl,fun w hw h => ?_⟩
  rw [node,Fixed.continuous hc]
  exact F_lt k (he _ (ha.plus hw).ot (ha.plus hw).bound (hh _ h))

theorem mul_above (hx : Small k x) (hy : isOT y = true) (hl : y < omega (app x one))
    (n : Nat) : ∃ m, n ≤ m ∧ y < mulT (omega x) m ∧ mulT (omega x) m < omega (app x one) := by
  obtain ⟨a,b,ha,hb⟩ := omega_succ_form hx.ot
  have ho : isOT (omega (app x one)) = true := isOT_omega (isOT_succ hx.ot)
  rw [hb] at ho hl
  obtain ⟨i,hi⟩ := fs_cof_omega _ ho (cof_succ_arg _ _) _ hy hl
  rw [fs_succ_arg,← ha] at hi
  have hm : StrictMono (mulT (omega x)) := strictMono_nat_of_lt_succ (mulT_lt_succ hx.single.2)
  refine ⟨n+i+1,by omega,hi.trans (hm (by omega : i < n+i+1)),?_⟩
  rw [hb,ha,← fs_succ_arg]
  exact (fs_ot_lt ho ⟨isOT_natT _,by rw [cof_succ_arg]; exact ⟨_,rfl⟩⟩).2

#print axioms arg_copies
#print axioms node_cofinal
end Ytosk.Inverse.Groups

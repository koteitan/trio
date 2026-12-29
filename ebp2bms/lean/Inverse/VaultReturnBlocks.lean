import Inverse.VaultReturnRank

/-! # A comparison of lists of grandchildren for the subscript

A bump contributes one power of omega for the entire list of its
children, including uncounted ones. We compare those lists before
forming either power. Neither list needs to be decreasing.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked
open T Forest V3Main.SeedPF ACpF
open Principal (standard)
variable {M : Mat} {d i j p n : Nat} {rk : Bool → Nat → Nat}
  {ρ : Valn} {P L R : List T} {A B : List (List T)} {s y : T}

def Leads {α : Type} (greater : α → α → Prop) (L R : List α) :=
  ∃ P x l r, L = P ++ x :: l ∧ R = P ++ r ∧ ∀ z ∈ r, greater x z

theorem Leads.map {α β : Type} {g : α → α → Prop} {f : β → β → Prop}
    {l r : List α} (h : Leads g l r) (F : α → β)
    (hf : ∀ x ∈ l, ∀ y ∈ r, g x y → f (F x) (F y)) :
    Leads f (l.map F) (r.map F) := by
  obtain ⟨P,x,a,b,rfl,rfl,hb⟩ := h
  refine ⟨P.map F,F x,a.map F,b.map F,by simp,by simp,?_⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact hf x (by simp) _ (List.mem_append_right _ hu) (hb _ hu)

/-- A sum after a shared prefix stays below the same prefix plus
the first unmatched left term. -/
theorem suffix_lt (hp : ∀ x ∈ P, isOT x = true)
    (hr : ∀ x ∈ R, Single x) (h : ∀ x ∈ R, x < psi s y z) :
    sumN (P ++ R) < add (sumN P) (psi s y z) := by
  induction R using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact lt_add_principal _ _ _
  | append_singleton r x ih =>
    have hs (a) (ha : a ∈ r) := hr _ (List.mem_append_left _ ha)
    have hi := ih hs (fun _ ha => h _ (List.mem_append_left _ ha))
    have hx : x ∈ r ++ [x] := by simp
    have hlt := h _ hx
    obtain ⟨ho,u,v,rfl⟩ := hr _ hx
    have hot : isOT (sumN (P ++ r)) = true := by
      apply isOT_sumN
      intro a ha
      rcases List.mem_append.mp ha with hm|hm
      · exact hp _ hm
      exact (hs _ hm).1
    rw [← List.append_assoc,sumN_snoc,sf_ot (isOT_add hot ho)]
    exact Divergence.add_below hi (fun q hq => hlt.trans_le (add_summands_ge _ _ hq))

theorem sum_strict (h : Leads (· > ·) L R) (hl : ∀ x ∈ L, Single x) (hr : ∀ x ∈ R, Single x) :
    sumN R < sumN L := by
  obtain ⟨P,k,l,r,rfl,rfl,hb⟩ := h
  have hp (x) (hx : x ∈ P) := (hl x (List.mem_append_left _ hx)).1
  obtain ⟨ho,s,y,rfl⟩ := hl k (by simp)
  have hlt := suffix_lt hp (fun _ hx => hr _ (List.mem_append_right _ hx)) hb
  have hle := le_sumN_appendO (P ++ [psi s y z]) l
    (fun x hx => (hl x (by simpa [List.append_assoc] using
      (List.mem_append_left l hx))).1)
    (fun x hx => (hl x (by simp [hx])).1)
  rw [sumN_snoc,sf_ot (isOT_add (isOT_sumN _ hp) ho),List.append_assoc,
    List.singleton_append] at hle
  exact hlt.trans_le hle

def Pieces (L : List (List T)) := ∀ r ∈ L, ∀ t ∈ r, Single t
def power (r : List T) := omega (sumN r)
def weight (A : List (List T)) := omega (sumN (one :: A.map power))
def Dominates (A B : List (List T)) := A = B ∨ Leads (Leads (· > ·)) A B

theorem power_single (h : ∀ t ∈ R, Single t) : Single (power R) :=
  ⟨isOT_omega (isOT_sumN _ (fun _ ht => (h _ ht).1)),omega_single _⟩

theorem Pieces.terms (h : Pieces A) : ∀ t ∈ one :: A.map power, Single t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact ⟨rfl,z,z,rfl⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact power_single (h _ hr)

theorem Pieces.ot (h : Pieces A) : isOT (weight A) = true :=
  (power_single h.terms).1

theorem weight_le (ha : Pieces A) (hb : Pieces B) (h : Dominates A B) : weight B ≤ weight A := by
  rcases h with rfl|hl
  · exact le_rfl
  have hp : Leads (· > ·) (A.map power) (B.map power) := by
    apply hl.map
    intro l hm r hn he
    exact omega_lt_omega (isOT_sumN _ (fun _ h => (hb _ hn _ h).1))
      (isOT_sumN _ (fun _ h => (ha _ hm _ h).1)) (sum_strict he (ha _ hm) (hb _ hn))
  obtain ⟨P,x,l,r,el,er,hd⟩ := hp
  have hs : Leads (· > ·) (one :: A.map power) (one :: B.map power) :=
    ⟨one::P,x,l,r,by rw [el];rfl,by rw [er];rfl,hd⟩
  exact (omega_lt_omega (isOT_sumN _ (fun _ h => (hb.terms _ h).1))
    (isOT_sumN _ (fun _ h => (ha.terms _ h).1)) (sum_strict hs ha.terms hb.terms)).le

/-- Keep each bump child as a separate summand, including empty rows. -/
def blocks (M : Mat) (ρ : Valn) (j : Nat) : List (List T) :=
  ((children M j).filter (fun c => decide (col M c = bump M j))).map
    (fun c => (children M c).map ρ.o)

theorem pieces_iff : Pieces (blocks M ρ j) ↔
    ∀ c ∈ children M j, col M c = bump M j → ∀ k ∈ children M c, Single (ρ.o k) := by
  simp only [Pieces,blocks,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]

theorem bump_weight (hp : Pieces (blocks M ρ j)) : bumpW M ρ j = weight (blocks M ρ j) := by
  have aux (l : List Nat) (hl : ∀ c ∈ l, c ∈ children M j) :
      sumN (one :: l.map (bumpTerm M ρ j)) =
      sumN (one :: ((l.filter (fun c => decide (col M c = bump M j))).map
        (fun c => (children M c).map ρ.o)).map power) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l c ih =>
      have sub : ∀ x ∈ l, x ∈ children M j := fun _ hx => hl _ (List.mem_append_left _ hx)
      have ht : ∀ t ∈ one :: l.map (bumpTerm M ρ j), isOT t = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · rfl
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        unfold bumpTerm
        split
        · rename_i hb
          exact isOT_omega (isOT_sumN _ (by
            rw [List.forall_mem_map]
            exact fun k hk => (pieces_iff.mp hp x (sub x hx) hb k hk).1))
        rfl
      rw [List.filter_append,List.map_append,List.map_singleton,← List.cons_append]
      by_cases he : col M c = bump M j
      · simp only [List.filter_cons,decide_eq_true he,if_true,List.filter_nil,List.map_append,
          List.map_singleton,← List.cons_append,sumN_snoc,ih sub]
        rw [bumpTerm,if_pos he]; rfl
      · rw [show bumpTerm M ρ j c = z by rw [bumpTerm,if_neg he],sumN_snoc_z ht,ih sub]
        simp [he]
  exact congrArg omega (aux (children M j) (fun _ h => h))

theorem subscript (hc : Cons M ρ) (hj : j < M.length) (he : entry M 1 j ≠ 0)
    (hz : entry M 2 j ≠ 0) (hp : par M 1 j = some i) (hi : isOT (ρ.v i) = true)
    (hs : Pieces (blocks M ρ j)) :
    ρ.v j = add (ρ.v i) (weight (blocks M ρ j)) := by
  rw [(hc _ hj).2,vRhs,if_neg he,if_neg hz,hp]
  change sf (add (ρ.v i) (bumpW M ρ j)) = _
  rw [bump_weight hs,sf_ot (isOT_add hi hs.ot)]

theorem right_pieces (h : Ready M (valuation M) rk n)
    (nn : Neighbors M i d j) (hr : rk false j < rk true n) :
    Pieces (blocks M (valuation M) j) := by
  have := nn.above
  have := nn.last
  apply pieces_iff.mpr
  intro c hc hb k hk
  have hm := (mem_children hk).2
  have hrk := ((h.rank j (mem_children nn.right).2).2.2 (by omega)).2.2
    (by omega) c hc hb k hk
  exact ⟨h.out _ hm (hrk.trans hr),o_psi_form h.cons hm⟩

theorem left_pieces (H : Data M p) (d : Nat) :
    Pieces (blocks (M.take p) (valuation (M.take p)) d) := by
  have hs := Sibling.take (i:=p) H.std
  exact pieces_iff.mpr (fun _ _ _ _ hk =>
    single_o (consistent hs.1 hs.2) H.pre (mem_children hk).2)

theorem block_bound (H : Data M p) (h : Ready M (valuation M) rk n)
    (nn : Neighbors M i d j) (hj : j < p) (hr : rk false j < rk true n)
    (hb : Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j)) :
    (valuation M).v j ≤ (valuation (M.take p)).v d := by
  have old := nn.old hj
  have ht := Sibling.take (i:=p) H.std
  have hid := (mem_children old.left).1
  have hdl := (mem_children old.left).2
  have hi := H.pre.ot_v _ (hid.trans hdl)
  have he := old.same
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
  have := old.above
  have := old.last
  have hp := par1_of_child (mem_children_iff.mp old.left).2
    (show entry (M.take p) 1 i < entry (M.take p) 1 d by omega)
  have hl := left_pieces H d
  have left := subscript (consistent ht.1 ht.2) hdl (by omega) (by omega) hp hi hl
  have hp' := par1_of_child (mem_children_iff.mp nn.right).2 nn.above
  have eq := read_step H hj (mem_children nn.right).1 (.inl hp')
  have hright := right_pieces h nn hr
  have := nn.above
  have := nn.last
  rw [subscript h.cons (mem_children nn.right).2 (by omega) (by omega) hp'
    (by rw [eq];exact hi) hright,left,eq]
  exact add_le_add_left _ (weight_le hl hright hb)

/-- The three checks refer only to lists below the calls being compared.
The right grandchild list includes every child of a bump. In the other
two checks, only counted children contribute. -/
structure Lists (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) : Prop where
  grand : ∀ i d j, Neighbors M i d j → j < p → rk false j < rk true n →
    ChgX M p false j → topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation (M.take p)).v j < (valuation M).v j →
      Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j)
  adjacent : ∀ A d j C, CL M n = A ++ d::j::C → j < p → C.length ≤ 1 →
    j ∈ CL (M.take p) n → ChgX M p true j →
    (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j →
    (valuation M).v d = (valuation M).v j → upg M j ≠ some (j+1) → CL M j ≠ [] →
    ¬ EqBlock M d j (M.length-j) →
      Divergence.Ordered ((valuation M).v j) (Divergence.kids M d) (Divergence.kids M j)
  returning : ∀ (A : List Nat) j d k, CL (M.take p) n = A ++ [j] →
    (valuation (M.take p)).o j < (valuation M).o j → (valuation M).v n < (valuation M).v j →
    Reentry M n j d k → rk true k < rk true n → (valuation M).v k = (valuation M).v n →
    CL M k ≠ [] → ¬ Matched M n k →
      Divergence.Ordered ((valuation M).v n) (Divergence.kids (M.take p) n) (Divergence.kids M k)

theorem Lists.suffice (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (test : Lists M p n rk) :
    Rise M p rk n ∧ HardTies M p n ∧ HardReturns M p n rk := by
  refine ⟨?_,?_,?_⟩
  · intro i d j nn hj hr hc ht hd hu
    exact block_bound H h nn hj hr (test.grand _ _ _ nn hj hr hc ht hd hu)
  · intro A d j C he hj hC hp hc hu hcol hv hn hne hd _ y w hy hw
    have ho := test.adjacent _ _ _ _ he hj hC hp hc hu hcol hv hn hne hd
    have hle := Divergence.tied_le h hh (by simp [he] : d ∈ CL M n) (by simp [he]) hv ho
    rw [hy,hw] at hle
    exact le_of_not_gt (fun hlt => hle.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨hv,hlt⟩)))
  · intro A j d k y w he hu hr hk hl hv hem _ _ _ _ _ hm _ _ _
    have ho := test.returning A j d k he hu hr hk hl hv hem hm
    exact return_le H h hh (by simp [he] : j ∈ CL (M.take p) n)
      (mem_children hk.2.1).2 hl hv ho

def ListChecks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → Lists M p n rk

theorem complete_of_lists (checks : ListChecks) : Complete :=
  complete (fun M p H hv ht rk n h hh => (checks M p H hv ht rk n h hh).suffice H h hh)

#print axioms sum_strict
#print axioms weight_le
#print axioms block_bound
#print axioms complete_of_lists

end Ytosk.Inverse.Extension.Walk.Ranked

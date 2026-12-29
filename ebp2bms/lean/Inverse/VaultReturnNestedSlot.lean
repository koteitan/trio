import Inverse.VaultReturnNestedBounds

/-! # At an early reversal, a fixed high index forces an exit in the matched prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem MiddleSlot.inner_block
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w) :
    CL (M.take (x+u)) (x+m) ≠ [] ∧
    (valuation (M.take (a+u))).v (a+m) = (valuation (M.take (x+u))).v (x+m) ∧
    (valuation (M.take (x+u))).o (x+m) < w ∧
    w ≤ (valuation (M.take (a+u))).o (a+m) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1

  have link := start.structural v.long len maps.1
  have old := Sibling.take (i:=i+u) hs
  have good := (hv _ il).1.1
  have ch := cl_mem_children f.counted
  have child : i+m ∈ children (M.take (i+u)) i := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have l : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have ne : CL (M.take (x+u)) (x+m) ≠ [] := by
    obtain ⟨j,hj,_⟩ := f.nonempty
    have eq := link.cl _ (by omega) l
    rw [show x+m+(i-x)=i+m by omega] at eq
    intro bad
    rw [eq,bad,List.map_nil] at hj;contradiction
  obtain ⟨A,ea,_⟩ := f.left
  have mem : x+m ∈ CL (M.take (x+u)) x := by simp [ea]
  have nb : TNB (M.take (x+u)) (x+m) := by
    intro j par
    rw [(mem_children_iff.mp (cl_mem_children mem)).2] at par;cases par
    exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1
  have ge := (last.path.absorbs H h hh prev small start.bot).2.1
  have hi := last.heart.before.trans last.size
  have vi := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have low := (start.floor hs hv len v.long maps.1 vi ge (by omega : x < x+m) (by omega) nb).1
  rw [show x+m+(i-x)=i+m by omega] at low
  obtain ⟨a',R,e⟩ := List.exists_cons_of_ne_nil ne
  have level := (extend (Sibling.take (i:=b) hs) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (A:=[]) (by rw [List.take_take,min_eq_left (by omega)];exact e :
      CL ((M.take b).take (x+u)) (x+m) = [] ++ a'::R)).choose_spec.2.2
  rw [List.take_take,min_eq_left (by omega)] at level
  obtain ⟨mid,top⟩ := v.source.high _ ch (by omega)
  have par := par1_of_child (mem_children_iff.mp child).2
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
  have root := maps.1.1
  have abs : Absorbs ((valuation M).v i) ((valuation M).v a) := by
    have le := last.ge
    rw [last.value] at le ⊢
    rcases child_increment H h hh (fun nn h' => prev nn (h'.trans_le last.path.rank))
        sm last.heart.zero last.child le with eq|⟨S,eq⟩
    · rw [eq];exact fun _ _ _ => rfl
    rw [eq];exact fun _ _ h' => add_omega_absorb h'
  have fix := fixed_index old (prior_part hv _) good
    (by rw [entry_take M 2 (by omega),last.heart.zero]) child (par1_entry_lt par)
    (by rw [entry_take M 2 (by omega),top]) (by
      intro bad
      obtain ⟨j,hj,_⟩ := f.nonempty
      exact List.ne_nil_of_mem hj (Walk.empty (sInvXJ_std old.1 old.2).1.toSInv (mem_children child).2 bad))
    vu (by rwa [root]) (by rwa [root]) f.above
  rw [root] at fix
  have pair := (v.link_step hs hv h small start.toInnerStart len last).explicit.2.high
    _ (mem_children child).1 (mem_children child).2
    (le1_par1_up (le1_self ((mem_children child).1.trans (mem_children child).2)) par (mem_children child).2)
  rw [show i+m+(a-i)=a+m by omega,fix] at pair
  exact ⟨ne,pair.2.trans (f.level.symm.trans level),low.trans_lt f.old,f.big.trans_eq pair.1.symm⟩

theorem MiddleSlot.inner_exit
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w) :
    ∃ q, BranchExit (M.take (x+u)) x (x+m) (x+q) ∧
      (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q) := by
  obtain ⟨_,fix,low,big⟩ := f.inner_block H hv h hh prev small start len last v
  obtain ⟨A,ea,_⟩ := f.left
  have mem : x+m ∈ CL (M.take (x+u)) x := by simp [ea]
  have ch := cl_mem_children mem
  by_contra! bad
  have bound := v.bounds H.std hv h small start len last ch fix (fun q ex _ => bad q ex)
  have pair := (bound _ (.refl _) (by have := f.inside;omega) (by
    intro j par
    rw [(mem_children_iff.mp ch).2] at par;cases par
    exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1)).1
  have := v.before
  have := start.before
  rw [show x+m+(a-x)=a+m by omega,← f.target] at pair
  exact big.not_gt (pair.strict (low.trans_le big).ne')


#print axioms MiddleSlot.inner_exit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

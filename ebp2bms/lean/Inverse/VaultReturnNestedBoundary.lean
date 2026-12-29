import Inverse.VaultReturnNestedTransfer

/-! # Strict growth at a closed branch forces an upgrade to the next sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem quiet_good (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (next : u ∈ children M i) (stop : upg M (u-1) = none)
    (mem : j ∈ CL M i) (lt : j < u) :
    (valuation (M.take u)).o j = (valuation M).o j := by
  have hl := (mem_children next).2
  have ij := (mem_children (cl_mem_children mem)).1
  have H : Data M (M.length-1) :=
    ⟨hs,by omega,(hv _ (by omega : M.length-1 < M.length)).1.1⟩
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have con := consistent hs.1 hs.2
  have h : Ready M (valuation M) rk i := ⟨con,hr,by omega,
    fun j l _ => hg.ot_v _ l,fun j l _ => hg.ot_o _ l⟩
  have hh : Earlier M (valuation M) rk i := fun _ l _ => (cl_vals con hg l).2
  apply quiet_interval H hv h hh hl _ stop ij lt (rank_at_child h mem)
  intro e a b path
  exact a.not_ge (anc0_par path b.ne (mem_children_iff.mp next).2).le

theorem MiddleSlot.next_high
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q)) :
    HighBranch M x (x+q+1) := by
  have next := (f.boundary H hv h hh prev small start len last v ex big).1
  obtain ⟨le,ql,_,hp,bot,more⟩ := ex.span
  have := start.len
  have := start.size
  have := f.pos
  have := f.inside
  have hs := H.std
  obtain ⟨_,_,low,_⟩ := f.inner_block H hv h hh prev small start len last v
  have jump : ∃ j, upg M (x+q) = some j := by
    cases e : upg M (x+q) with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have eq : x+q+1 = x+u := by
        by_contra ne
        have := (more (by omega) (by omega)).2
        rw [e] at this;contradiction
      obtain ⟨A,ea,_⟩ := f.left
      obtain ⟨R,er⟩ := short_cl hs hv (by omega : x+u ≤ b) start.size.le x
      have corr := quiet_good (Sibling.take (i:=b) hs) (prior_part hv _) (hv _ start.size).1.1
        (show x+q+1 ∈ children (M.take b) x by
          rw [children_take,List.mem_filter];exact ⟨next,decide_eq_true (by omega)⟩)
        (by rw [Nat.add_sub_cancel,upg_take M (by omega),e])
        (show x+m ∈ CL (M.take b) x by simp [er,ea]) (by omega)
      rw [List.take_take,min_eq_left (by omega),eq,← f.target] at corr
      exact (low.ne corr).elim
  obtain ⟨j,jump⟩ := jump
  obtain ⟨p',h',par,col',_⟩ := upg_spec jump
  rw [hp] at h'
  cases h'
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain rfl : j = x+q+1 := by
    by_contra ne
    have := upg_climb_e0 jump ne
    have := e0_of_col col'
    have := X.r0p _ _ (mem_children_iff.mp next).2
    omega
  refine ⟨anc0_of_child next,?_⟩
  intro c hc l
  rcases l.eq_or_lt with rfl|l
  · exact ⟨T0H10Core.par1_row_eq_succ X.r1s par,(e2_of_col col').trans (by rw [start.zero])⟩
  exact start.left.high _ hc (by omega)

theorem Layer.rise_child (hs : standard M) (f : Layer M x i u) (hl : x+u ≤ b) (hj : x ≤ j)
    (hk : j < k) (ku : k < x+u)
    (pc : par (M.take b) 0 k = some j) (gt : entry (M.take b) 1 j < entry (M.take b) 1 k) :
    entry M 1 (j+(i-x)) < entry M 1 (k+(i-x)) := by
  have := f.before
  rw [par_take M 0 _ (by omega)] at pc
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at gt
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  rw [show x+l+(i-x) = i+l by omega,show x+m+(i-x) = i+m by omega]
  exact par1_entry_lt ((f.parent_iff hs (by omega : m < u)).mp (par1_of_child pc gt))


#print axioms MiddleSlot.next_high
#print axioms Layer.rise_child
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

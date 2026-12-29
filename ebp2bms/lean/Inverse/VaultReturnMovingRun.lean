import Inverse.VaultReturnMovingExit

/-! # A later high summand rules out every moving exit before it -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {U : T}

theorem MovingExit.progress (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : MovingExit M i b t d c U) (zero : entry M 2 i = 0) (br : HighBranch M i (b-1))
    (tb : t < b) (bl : b < M.length) (ot : isOT U = true)
    (lt : (valuation (M.take b)).v i < U) (ab : Absorbs ((valuation (M.take b)).v i) U)
    (later : k ∈ CL (M.take b) i) (dk : d < k)
    (high : U < (valuation (M.take b)).v k) :
    MovingExit M i b t (c+1) (c+3) U ∧ c+1 < k := by
  have hs := H.std
  obtain ⟨tr,ch,jump⟩ := f.step hs hv zero br tb bl ot lt ab
  have full := tr.lift
  have len := tr.size
  rw [List.length_take] at len
  have := (mem_children ch).1
  obtain ⟨mid,top⟩ := br.high _ ch (by omega)
  have sh := Sibling.take (i:=t) hs
  have good := (hv _ (tb.trans bl)).1.1
  have long := full.take (by omega : c+1+2 < b)
  have old : c+1 ∈ children (M.take t) i := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have new : c+1 ∈ children (M.take b) i := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have root := read_prefix hs hv (by omega : c+1 < t) (mem_children ch).1 (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  rw [← read_prefix hs hv (by omega : c+1 < b) (mem_children ch).1 bl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))] at root
  obtain ⟨above,oe⟩ := tr.value sh good old
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  rw [root] at above oe
  have valid := (hv _ bl).1.1
  obtain ⟨pos,ne⟩ := long.value (Sibling.take hs) valid new
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  have move := f.move
  have big := f.big
  have hi := f.high
  rw [left_jump hs hv bl (by omega) jump] at hi big
  rw [left_jump hs hv (tb.trans bl) (by omega) jump,oe] at move big
  obtain ⟨mov,up⟩ := moving_om (valid.ot_v _ ((mem_children new).1.trans (mem_children new).2)) ot
    (good.ot_v _ tr.size) (valid.ot_v _ long.size) lt ab above (hi.trans_eq ne)
    ((z_le _).trans_lt pos) move (ne.symm.trans_le big)
  have kl := cl_mem_children later
  rw [children_take,List.mem_filter] at kl
  obtain ⟨dc,_,path,_⟩ := f.ex.span
  have cd := f.ex.child
  rw [children_take,List.mem_filter] at cd
  have ck := long.before_counted (d:=c) (Sibling.take hs) later (by
    by_contra! le
    exact not_anc_sib cd.1 kl.1 dk.ne (anc_between path k dk.le (by omega))) (by rw [upg_take M (by omega)];exact jump) (by rw [List.length_take];omega)
  have pt : ExitPoint M i (c+1) (c+3) := ⟨ch,(anc0_of_child full.bumpChild).trans
    (anc0_of_child full.grand),full.parent ch (by omega),(full.leaf hs).1⟩
  have next : U < (valuation (M.take b)).v (c+3) := by
    by_contra! low
    exact high.not_ge ((pt.later H hv ht zero br (by omega) bl (low.trans_lt hi) later ck).trans low)
  have cut := pt.take (by omega : c+3 < t)
  refine ⟨⟨⟨old,cut.path,cut.par,cut.bot,tr.size,?_⟩,next,mov,up⟩,ck⟩
  by_cases end' : c+3+1 = (M.take t).length
  · exact .inl end'
  rw [List.length_take] at end'
  obtain ⟨later',j'⟩ := full.guide hs ch br zero (by omega) (by omega)
  right
  exact ⟨by rw [children_take,List.mem_filter];exact ⟨later',decide_eq_true (by omega)⟩,
    by rw [upg_take M (by omega)];exact j'⟩

theorem MovingExit.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : MovingExit M i b t d c U) (zero : entry M 2 i = 0) (br : HighBranch M i (b-1))
    (tb : t < b) (bl : b < M.length) (ot : isOT U = true)
    (lt : (valuation (M.take b)).v i < U) (ab : Absorbs ((valuation (M.take b)).v i) U)
    (later : k ∈ CL (M.take b) i) (dk : d < k)
    (high : U < (valuation (M.take b)).v k) : False := by
  suffices ∀ N d c, t ≤ N+c → MovingExit M i b t d c U → d < k → False by
    exact this t d c (by omega) f dk
  intro N
  induction N with
  | zero =>
    intro j q bound bad _
    have := bad.ex.span.2.1
    omega
  | succ N ih =>
    intro j q bound bad jk
    obtain ⟨next,le⟩ := bad.progress H hv ht zero br tb bl ot lt ab later jk high
    exact ih _ _ (by omega) next le


#print axioms MovingExit.impossible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

import Ytosk.V3T2SeedSV
import Ytosk.V3T2Top
import Ytosk.V3InvJ
import Ytosk.V3Total
import Ytosk.V3Spine
import Ytosk.V3Exist

/-! # External references of a returning subtree

Indices are zero-based. On the path from i to k the middle entry rises
strictly above its value at i, then first returns to that value or below at k.
Only the final node of the subtree can inspect a column on its right.
-/

namespace Ytosk.ReturnTree
open T
variable {M N : Mat} {i k d x y t : Nat} {ρ σ : Valn} {rk : Bool → Nat → Nat}

structure First (M : Mat) (i k : Nat) : Prop where
  path : Anc0 M i k
  low : entry M 1 k ≤ entry M 1 i
  high : ∀ a, Anc0 M i a → Anc0 M a k → a ≠ i → a ≠ k → entry M 1 i < entry M 1 a
  middle : ∃ d, Anc0 M i d ∧ d ≠ i ∧ par M 0 k = some d

theorem first_of_guard (ha : Anc0 M i d) (hg : TRIO.le1 M i d) (hne : d ≠ i)
    (hc : k ∈ children M d) (hl : entry M 1 k ≤ entry M 1 i) : First M i k := by
  have hp := (mem_children_iff.mp hc).2
  refine ⟨.step hp ha,hl,?_,d,ha,hne,hp⟩
  intro a hia hak hai hne'
  exact (le1_window hg.2.1 ha).mp hg a hia (anc0_par hak hne' hp) hai

theorem First.zero (h : First M i k) (I : SInv M) : entry M 2 i = 0 := by
  obtain ⟨d,hd,hne,hdp⟩ := h.middle
  obtain ⟨c,hc,hcd⟩ := anc0_child hd (Ne.symm hne)
  have hck := par_lt _ _ _ _ hdp
  have hc' := par_lt _ _ _ _ hc
  have hcl := hcd.le
  have hcM : c < M.length := by
    have := anc0_lt_len hd (Ne.symm hne)
    omega
  have he := h.high c (.step hc (.refl _)) (.step hdp hcd) (by omega) (by omega)
  by_contra hn
  have := I.z2 i
  exact he.not_ge (I.z1c i c (by omega) (mem_children_iff.mpr ⟨hcM,hc⟩))

private theorem earlier (hx : Anc0 M x t) (hy : Anc0 M y t) (hlt : x ≤ y) : Anc0 M x y := by
  rcases anc0_total hx hy with h|h
  · exact h
  · exact (le_antisymm hlt h.le) ▸ Anc0.refl _

/-- A middle-row ancestor cannot lie in the skipped interval [i,k). -/
theorem First.noMiddle (h : First M i k) (hx : Anc0 M k x)
    (hy : Anc0 M y x) (hg : TRIO.le1 M y x) (hyk : y < k) : y < i := by
  by_contra hi
  have hyk' := earlier hy hx hyk.le
  have hiy := earlier h.path hyk' (by omega)
  have he := (le1_window hg.2.1 hy).mp hg k hyk' hx (by omega)
  by_cases heq : y = i
  · subst y; exact he.not_ge h.low
  exact he.not_ge (h.low.trans (h.high y hiy hyk' heq hyk.ne).le)

theorem First.weak (h : First M i k) (hx : Anc0 M k x)
    (hp : par M 1 x = some y) (hy : y < k) : y < i := by
  have ha := anc0_of_par M 1 y x hp
  have hxm := anc0_lt_len ha (par_lt _ _ _ _ hp).ne
  exact h.noMiddle hx ha (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hxm)) hp hxm) hy

theorem First.strong (h : First M i k) (hx : Anc0 M k x)
    (hp : par M 2 x = some y) (hy : y < k) : y < i := by
  have ha := anc0_of_par M 2 y x hp
  have hxm := anc0_lt_len ha (par_lt _ _ _ _ hp).ne
  obtain ⟨_,_,_,_,hg,_⟩ := (par2_iff M hxm).mp hp
  exact h.noMiddle hx ha hg hy

/-- Even ancestor upgrades skip the entire interval, including i. -/
theorem First.upgrade (h : First M i k) (I : SInv M) (hx : Anc0 M k x)
    (hu : upg M x = some y) (hy : y < k) : y < i := by
  obtain ⟨m,hm,hp,_,he|⟨ha,_⟩⟩ := upg_facts hu
  · have := hx.le; omega
  have hmi := h.weak hx hm ((par_lt _ _ _ _ hp).trans hy)
  by_contra hiy
  have hei := earlier (h.path.trans hx) ha (by omega)
  have hne : i ≠ y := by
    intro he; subst y
    have := upg_target_e2 hu
    have := h.zero I
    omega
  exact hmi.not_ge (anc0_par hei hne hp).le

/-- The inclusive end of the subtree at k. -/
structure Ends (M : Mat) (k t : Nat) : Prop where
  last : Anc0 M k t
  size : t < M.length
  stop : ¬ Anc0 M k (t+1)

theorem Ends.bound (b : Ends M k t) (h : Anc0 M k x) : x < t+1 := by
  have := b.last.le
  by_contra hn
  exact b.stop (anc_between h _ (by omega) (by omega))

theorem Ends.child (b : Ends M k t) (hx : Anc0 M k x) (hc : y ∈ children M x) :
    y < t+1 := b.bound (hx.trans (anc0_of_child hc))

theorem Ends.kids (b : Ends M k t) (hx : Anc0 M k x) :
    children (M.take (t+1)) x = children M x := by
  rw [children_take,List.filter_eq_self]
  intro y hy
  exact decide_eq_true (b.child hx hy)

theorem Ends.counted (b : Ends M k t) (I : SInv M) (hx : Anc0 M k x)
    (hy : y ∈ children M x) : Counted (M.take (t+1)) x y ↔ Counted M x y := by
  have ha := hx.trans (anc0_of_child hy)
  have he := b.bound ha
  have ht := topped_eq_of (b.kids ha) (fun _ hz => col_take _ (b.child ha hz))
    (bump_take _ he)
  unfold Counted
  rw [col_take _ he, bump_take _ (b.bound hx),ht]
  by_cases hh : topped M y = true
  · have hu := UAT_take I.r0p I.z2 I.sibDec I.z1c I.uab (t+1)
    have hle : t+1 ≤ (M.take (t+1)).length := by
      rw [List.length_take]; have := b.size; omega
    rw [isUpg_topped_take (Nat.succ_le_of_lt b.size) hle (by rw [List.take_take, min_self]) I.uat hu he (ht.trans hh) hh]
  · simp [hh]

/-- A finite approximation with external subscripts supplied as parameters.
The matrix P is the prefix through the final vertex t. The value of v(t)
is given separately, so no call has to inspect the column after t. -/
def run (P : Mat) (k t : Nat) (env : Nat → T) (tip : T) : Nat → Valn
  | 0 => ⟨fun _ => z, env⟩
  | n+1 =>
    let prev := run P k t env tip n
    ⟨oRhs P prev, fun x => if x < k then env x else if x = t then tip else vRhs P prev x⟩

theorem run_external (P : Mat) (env : Nat → T) (tip : T) (n : Nat) (hx : x < k) :
    (run P k t env tip n).v x = env x := by
  cases n <;> simp [run,hx]

/-- External reads of v all have index strictly less than i. -/
structure Access (M : Mat) (i k : Nat) : Prop where
  weak : ∀ {x y}, Anc0 M k x → par M 1 x = some y → y < k → y < i
  upgrade : ∀ {x y}, SInv M → Anc0 M k x → upg M x = some y → y < k → y < i

theorem First.access (h : First M i k) : Access M i k :=
  ⟨h.weak,h.upgrade⟩

theorem no_external (hz : entry M 1 k = 0) : Access M 0 k := by
  have weak {x y} (hx : Anc0 M k x) (hp : par M 1 x = some y) (hy : y < k) : y < 0 := by
    obtain ⟨ha,_,he,hb⟩ := par1_facts hp
    have h' := earlier ha hx hy.le
    by_cases hk : k = x
    · subst x; omega
    have := hb _ h' hx hy.ne' hk
    omega
  refine ⟨weak,?_⟩
  intro x y _ hx hu hy
  obtain ⟨m,hm,hp,_⟩ := upg_facts hu
  have := weak hx hm ((par_lt _ _ _ _ hp).trans hy)
  omega

/-- No information from [i,k) or beyond t is required. -/
theorem run_correct (h : Access M i k) (b : Ends M k t) (I : SInv M)
    (hc : Cons M ρ) (hr : Rk M rk) {env : Nat → T} (he : ∀ j, j < i → env j = ρ.v j)
    (n : Nat) (x : Nat) (hx : Anc0 M k x) :
    let a := run (M.take (t+1)) k t env (ρ.v t) n
    (rk true x < n → a.o x = ρ.o x) ∧ (rk false x < n → a.v x = ρ.v x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let a := run (M.take (t+1)) k t env (ρ.v t) n
    have ht := b.bound hx
    have hxM : x < M.length := by have := b.size; omega
    have hk := hx.le
    obtain ⟨hvo,hco,hv⟩ := hr _ hxM
    have sub (j) (hj : j < k → j < i) (hlt : j ≤ t) (hrj : rk false j < n) :
        a.v j = ρ.v j := by
      by_cases hjk : j < k
      · exact (run_external _ _ _ n hjk).trans (he j (hj hjk))
      exact (ih j (anc_between b.last _ (by omega) hlt)).2 hrj
    constructor
    · intro hn
      change oRhs (M.take (t+1)) a x = _
      rw [oRhs_takeX (fun _ hy => b.child hx hy) (fun _ hy => b.counted I hx hy), (hc _ hxM).1]
      apply oRhs_congr ((ih x hx).2 (by omega))
      intro c hy hn' hu
      have := hco c hy hn' hu
      exact (ih _ (hx.trans (anc0_of_child hy))).1 (by omega)
    · intro hn
      change (if x < k then env x else if x = t then ρ.v t else vRhs (M.take (t+1)) a x) = _
      rw [if_neg (by omega : ¬ x < k)]
      by_cases hxt : x = t
      · simp [hxt]
      have hxt' : x+1 < t+1 := by omega
      rw [if_neg hxt, vRhs_takeX ht (upg_take _ hxt') (fun _ =>
        ⟨fun _ hy => b.child hx hy, fun _ hy _ _ hz => b.child (hx.trans (anc0_of_child hy)) hz⟩),
        (hc _ hxM).2]
      apply vRhs_congr
      · intro m h1 hp
        have := (hv h1).1 _ hp
        have := par_lt _ _ _ _ hp
        exact sub m (h.weak hx hp) (by omega) (by omega)
      · intro j h1 h2 hu
        have := (hv h1).2.1 h2 _ hu
        have hj : j ≤ t := by
          obtain ⟨_,_,_,_,he|⟨_,hlt⟩⟩ := upg_facts hu <;> omega
        exact sub j (h.upgrade I hx hu) hj (by omega)
      · intro c hy h1 h2 hb j hj
        have := (hv h1).2.2 h2 c hy hb j hj
        exact (ih _ ((hx.trans (anc0_of_child hy)).trans (anc0_of_child hj))).1 (by omega)

/-- For two standard continuations, equality of the earlier subscripts
and of the final subscript gives equality throughout the subtree.
No Good3, comparison or standardness of the outputs is assumed. -/
theorem same_prefix (sm : Std M) (nm : M ≠ SRO) (sn : Std N) (nn : N ≠ SRO)
    (h : Access M i k) (g : Access N i k) (b : Ends M k t) (c : Ends N k t)
    (hp : M.take (t+1) = N.take (t+1)) (hm : Cons M ρ) (hn : Cons N σ)
    (he : ∀ j, j < i → ρ.v j = σ.v j) (ht : ρ.v t = σ.v t)
    (hx : k ≤ x) (hl : x ≤ t) : ρ.o x = σ.o x ∧ ρ.v x = σ.v x := by
  obtain ⟨r,hr⟩ := rk_std sm nm
  obtain ⟨s,hs⟩ := rk_std sn nn
  let n := r true x + s true x + 1
  have H := run_correct h b (sInvXJ_std sm nm).1.toSInv hm hr
    (env := ρ.v) (fun _ _ => rfl) n x (anc_between b.last _ hx hl)
  have G := run_correct g c (sInvXJ_std sn nn).1.toSInv hn hs he n x (anc_between c.last _ hx hl)
  have := (hr x (hl.trans_lt b.size)).1
  have := (hs x (hl.trans_lt c.size)).1
  rw [hp,ht] at H
  dsimp only [n] at H G
  exact ⟨(H.1 (by omega)).symm.trans (G.1 (by omega)), (H.2 (by omega)).symm.trans (G.2 (by omega))⟩

theorem Ends.prefix (b : Ends M k t) : Ends (M.take (t+1)) k t := by
  have := b.size
  have hl : (M.take (t+1)).length = t+1 := by rw [List.length_take];omega
  refine ⟨?_,by omega,fun h => b.stop (anc0_of_take h)⟩
  exact (anc0_congr_le (B:=t) (fun _ h => par_take M 0 _ (by omega : _ < t+1)) le_rfl).mpr b.last

#print axioms no_external
#print axioms First.weak
#print axioms First.strong
#print axioms First.upgrade
#print axioms run_correct
#print axioms same_prefix

end Ytosk.ReturnTree

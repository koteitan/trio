import Inverse.VaultReturnVisitFirst

/-! # Every matched triple leaf on the left strictly exceeds the next return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P R : List T} {w : T}
set_option maxHeartbeats 800000 in
theorem Visit.triple_prefix (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w) (fit : Fit M x i r t)
    (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (len : x+t < b) (bl : b < M.length)
    (total : kids (M.take b) x = (P ++ [w]) ++ R)
    (fixed : P.map (sh ((valuation (M.take b)).v x) ((valuation M).v a)) = P)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (ch : x+m ∈ children M x) (f : Triple M (x+m)) (l : m+2 < t) :
    i+m+3 ≤ k ∧ rk false (i+m+2) < rk true i ∧
    BoundIndex ((valuation (M.take b)).v x) ((valuation M).v a)
      ((valuation M).v (i+m+2)) ((valuation (M.take b)).v (x+m+2)) := by
  have hs := H.std
  have target := br.copy hs fit (by omega)
  have := fit.size
  have iz : entry M 2 i = 0 := by
    rcases step.next with ⟨_,f,_⟩|⟨_,f⟩ <;> exact f.zero
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have := (mem_children ch).1
    have cr := fit.forward_child hs (by omega : m < t) ch
    obtain ⟨hm,hz⟩ := br.high _ ch (by omega)
    obtain ⟨rm,rz⟩ := target.high _ cr (by omega)
    have fr := fit.forward_triple hs l ch (by omega) f
    have bound : i+m < k ∧ rk false (i+m) < rk true i ∧
        BoundIndex ((valuation (M.take b)).v x) ((valuation M).v a)
          ((valuation M).v (i+m)) ((valuation (M.take b)).v (x+m)) := by
      by_cases first : m = 1
      · subst m
        exact step.first hs hv h hh hr bl (by omega) ⟨ch,hm,hz⟩ ⟨cr,rm,rz⟩ f fr
          (by omega) total fixed le
      obtain ⟨j,rfl,child,old⟩ := f.previous hs ch (by omega) hz first
      obtain ⟨before,small,cmp⟩ := ih j (by omega) child old (by omega)
      have child' := fit.forward_child hs (by omega : j < t) child
      have mid := (br.high _ child (by omega)).1
      have other := fit.forward_triple hs (by omega) child (by omega) old
      have jump := (old.guide hs child br zero (by omega) (by omega)).2
      have jump' := (other.guide hs child' target iz (by omega) (by omega)).2
      have pos : entry M 1 (i+j+2) ≠ 0 := by
        rw [other.mid,(target.high _ child' (by omega)).1];omega
      have bot := (other.leaf hs).1
      have sm := (((h.rank _ other.size).2.2 pos).2.1 bot _ jump').trans small
      rw [upgraded h other.size (small.trans hr) pos bot jump',
        left_jump hs hv bl (by omega : x+j+2+1 < b) jump] at cmp
      exact ⟨fr.before_counted hs step.child before jump' other.size,sm,cmp⟩
    obtain ⟨before,small,cmp⟩ := bound
    have valid := (hv _ bl).1.1
    have old := f.take (by omega : x+m+2 < b)
    obtain ⟨pos,repr⟩ := old.value (Sibling.take hs) valid
      (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
        x+m ∈ children _ x)
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),hz])
    obtain ⟨sm,gt,repr'⟩ := fr.ranked hs h hh cr (by omega) rz hr small
    obtain ⟨ck,lo⟩ := fr.visit_floor H hv ht h hh prev hr step cr rm before sm gt
    have hi := (mem_children cr).1.trans (mem_children cr).2
    have vi := h.sub _ hi ((h.rank _ hi).1.trans hr)
    have va := h.sub _ step.size ((h.rank _ step.size).1.trans (step.smaller.trans hr))
    rw [repr,repr'] at cmp
    exact ⟨ck,sm,cmp.strip (valid.ot_v _ (by rw [List.length_take];omega)) vi va
      (valid.ot_v _ old.size) le step.ge ab pos lo⟩


#print axioms Visit.triple_prefix
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

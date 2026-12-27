import Inverse.Strip

/-! # The matrices ending just before a (211) block -/
namespace Ytosk.Inverse.Strip
open T Relation Forest Groups Markers
open Third (offset)
variable {M : Mat} {k m j q i p t : Nat} {ρ : Valn}

def high (k j : Nat) := tw (natT j) (k+1)
def out (k m j : Nat) := psi (natT j) (high k m) z

theorem stem_data (k : Nat) :
    (valuation (stem k)).o 0 = F k wT ∧ Snoc.arg (stem k) = tw wT (k+1) ∧
    evaluate (stem k) = F k wT := by
  have h := Gaps.stem_state k
  have hv := Third.pattern k 1
  have he : (Third.C k 0 1).1 = stem k := by
    change expand (B k 1).1 1 = _
    rw [B_one,chunk,expand_one,Mlen_length,Mlen_take (by omega)]; rfl
  rw [he] at hv
  have hc := consistent h.1 h.2
  have hu := hv.evaluate_block hc (show 0 < 1 by decide)
  rw [Third.start_zero] at hu
  have ho : (valuation (stem k)).o 0 = F k wT := hu
  have hot : isOT (F k wT) = true := Third.out_ot k 1 0
  have ha := atom hc (hv.atomic (by omega)) h.1 h.2 (by rw [ho]; exact hot)
  refine ⟨ho,?_,(ha.value h.1 h.2).trans ho⟩
  have b := hv.block (show 0 < 1 by decide)
  have hr := b.roots
  rw [Third.start_zero] at hr
  have hf := hv.leaf hc (show 0+1 = 1 from rfl)
  have ht := hv.first_cnt (show 0 < 1 by decide) (.inr rfl) (valuation (stem k))
  rw [Third.start_zero] at hf ht
  unfold Snoc.arg
  rw [hr,List.range_succ_eq_map,List.map_cons,List.map_cons,ht,hf]
  change sumN (Third.high k 1 :: _) = Third.high k 1
  apply sumN_cons_zeros (Third.high_ot _ _)
  intro x hx
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv'
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hi
  by_cases hi' : i+1 < k
  · simpa using hv.erase (show 0 < 1 by decide) (by omega) hi' (valuation (stem k))
  have hq : topped (stem k) (offset (Third.start k 0) k) = true := by
    rw [topped,b.kids le_rfl,Third.Block.endpoint,← Third.start_succ,hv.len,if_neg (lt_irrefl _)]
    rfl
  have hq' : topped (stem k) (offset 0 i.succ) = true := by
    rw [show i.succ = k by omega]; simpa using hq
  have hp : isUpg (stem k) (offset 0 i.succ) = true := by simpa using b.upgraded this
  simp [cnt,hp,hq']

theorem hot (k : Nat) : isOT (F k wT) = true := Third.out_ot k 1 0

theorem fseq (k n : Nat) : fs (F k wT) (natT n) = F k (natT n) := by
  have h : fs wT (natT n) = mulT one n := fs_succ_arg z z n
  rw [Fixed.continuous (show cof wT = .omega from rfl),h]
  congr 1
  clear h
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (psi z z) ih

theorem valid (k n : Nat) : isOT (F k (natT n)) = true ∧ F k (natT n) < F k wT := by
  have hc : cof (F k wT) = .omega := by
    have ht := (Third.continuity (show cof wT = .omega from rfl) (k+1)).1
    rw [F,cof,if_neg (by rw [tw]; simp)]
    split
    · rfl
    rw [ht]
  rw [← fseq]
  exact fs_ot_lt (hot k) ⟨isOT_natT n,by rw [hc]; exact ⟨n,rfl⟩⟩

theorem mono : StrictMono natT := by
  apply strictMono_nat_of_lt_succ
  intro i; rw [Snoc.nat_next]; exact lt_succ_self _

theorem lt_Om (n : Nat) : natT n < Om one := natT_lt_om z n

theorem tw_pos (j k : Nat) : z < tw (natT (j+1)) k := by
  cases k with
  | zero => exact mono (show 0 < j+1 by omega)
  | succ => exact z_lt_psi _ _ _

theorem high_ge (k j : Nat) : Om one ≤ high k (j+1) := by
  apply le_of_not_gt
  intro h
  have hh := (lt_om_iff.mp h).resolve_left (by simp [high,tw])
  exact (tw_pos j k).ne' (lt_one_iff.mp hh)

theorem last_nat (j : Nat) : last (natT (j+1)) = one := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem add_nat (j : Nat) : add (natT j) one = natT (j+1) := by
  rw [add_one_eq_succ (isOT_natT j)]; exact (Snoc.nat_next j).symm

theorem high_ot (k j : Nat) : isOT (high k j) = true := tw_ot (isOT_natT j) _

theorem out_ot (k m j : Nat) : isOT (out k m j) = true := by
  have ho := (valid k m).1
  exact isOT_psi_iff.mpr ⟨isOT_natT j,high_ot _ _,rfl,z_le _,fun g hg =>
    comps_lt ho g (comps_mono (z_le _) hg)⟩

theorem high_mono (k : Nat) : StrictMono (high k) := fun _ _ h => tw_lt (mono h) _

theorem high_fixed (k j : Nat) : omega (high k (j+1)) = high k (j+1) := by
  have he : ¬ high k (j+1) < E0 :=
    ((by decide : E0 < Om one).trans_le (high_ge _ _)).not_gt
  unfold high at *
  rw [tw,omega_big (high_ot k (j+1)) he]; rfl

theorem last_high (k j : Nat) : last (high k j) = high k j := rfl

theorem absorb (k j : Nat) : add (natT j) (high k (j+1)) = high k (j+1) := by
  cases j with
  | zero => rfl
  | succ j =>
    change add (psi z z (natT j)) (psi (tw (natT (j+2)) k) z z) = _
    rw [add_psi_psi,if_pos (by exact (lt_Om 1).trans_le (high_ge k (j+1)))]; rfl

theorem cut_high (k : Nat) (hl : j < m) :
    cut (add (natT j) one) (high k m) = high k m := by
  have hh : natT j < tw (natT m) k := by
    cases k with
    | zero => exact mono hl
    | succ k =>
      cases m with
      | zero => omega
      | succ m => exact (lt_Om _).trans_le (high_ge _ _)
  have hn : ¬ high k m < psi (add (natT j) one) z z := by
    intro he
    have ht : add (natT j) one ≤ tw (natT m) k := by
      rw [add_one_eq_succ (isOT_natT j)]; exact Ytosk.succ_le_of_lt hh
    rcases lt_or_eq_of_le ht with h|h
    · exact (psi_lt_psi.mpr (.inl h)).not_gt he
    · rw [h] at he; exact (lt_irrefl _ he)
  rw [high,tw,cut,cut,if_neg (fun h => hn h.2)]

theorem normalize (hs : i ≤ j) (hl : j < m) {b : T} (hb : b < high k m) :
    sp (natT i) b (out k m j) = out k m i := by
  have hh : psi (natT i) z z < out k m j := by
    rcases hs.eq_or_lt with rfl|h
    · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
    exact psi_lt_psi.mpr (.inl (mono h))
  rw [out,sp,if_pos ⟨hb,hh⟩]
  simp only [cut_high k hl,sub]
  rw [if_neg (by exact lt_irrefl' _),add_z_right]; rfl

theorem compress (k : Nat) (hs : i ≤ j) (hl : j < m) :
    sf (psi (natT i) (out k m j) z) = out k m i := by
  rw [sf,sf_ot (isOT_natT i),sf_ot (out_ot _ _ _),sf,add_z_right]
  exact normalize hs hl (z_lt_psi _ _ _)

theorem combine (k : Nat) (hl : j+1 < m) :
    sf (psi (natT j) (add (high (k+1) (j+1)) (out (k+1) m (j+1))) z) =
    out (k+1) m j := by
  have hh : ¬ high (k+1) (j+1) < out (k+1) m (j+1) :=
    (psi_lt_psi.mpr (.inl ((lt_Om _).trans_le (high_ge k j)))).not_gt
  rw [sf,sf_ot (isOT_natT j),sf_ot (isOT_add (high_ot _ _) (out_ot _ _ _)),sf,add_z_right]
  change sp (natT j) z (add (psi (high k (j+1)) z z) (psi _ _ z)) = _
  rw [add_psi_psi,if_neg (by exact hh),add_z_left,sp,if_neg (fun h => lt_irrefl' z h.1),add_z_left]
  exact normalize (Nat.le_succ j) hl (high_mono _ hl)


namespace Block
variable (b : Block M k p j) (hc : Cons M ρ) (hv : ρ.v p = natT j)
include b hc hv

theorem sub {i r : Nat} (hi : i+r+1 = k) : ρ.v (offset p i) = high r (j+1) := by
  have hn : i < k := by omega
  have hh : offset p i+2 < M.length := by
    have := b.len; unfold offset; unfold span at *; omega
  suffices he : ρ.v (offset p i+2) = tw (natT (j+1)) r by
    rw [(hc _ (b.limit hn)).2,vRhs,e1_of_col (b.acol hn),e2_of_col (b.acol hn),
      if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA hn,vOpt,hv,b.bump_kids hn,
      List.map_singleton,bumpTerm,if_pos (b.bumpA hn),b.kidsB hn,List.map_singleton,
      (hc _ hh).1,oRhs,b.kidsD hn,List.map_nil,sumN_nil,
      he,show psi (tw (natT (j+1)) r) z z = high r (j+1) from rfl,sf_ot (high_ot r (j+1)),sumN_single (high_ot r (j+1)),high_fixed,
      sumN_one_cons_gt (show Single (high r (j+1)) from ⟨high_ot _ _,_,_,rfl⟩)
        ((by decide : one < Om one).trans_le (high_ge r j)),sumN_single (high_ot _ _),
      high_fixed,absorb,sf_ot (high_ot _ _)]
  have hp : par M 1 (offset p i+2) = some p := by
    rw [offset,Nat.add_assoc p]
    apply b.parOne (by omega) (by unfold span; omega)
    exact hh
  rw [(hc _ hh).2,vRhs,e1_of_col (b.dcol hn),e2_of_col (b.dcol hn),
    if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv]
  cases r with
  | zero =>
    rw [b.lastD (by omega)]
    simp only [add_nat,sf_ot (isOT_natT _),tw]
  | succ r =>
    have ih := sub (i := i+1) (r := r) (by omega)
    rw [b.upgradeD (by omega)]
    simp only [ih,last_high,absorb,sf_ot (high_ot _ _)]
    rfl
termination_by r

theorem front (hk : 0 < k) : ρ.o (offset p 0) = high k (j+1) := by
  rw [(hc _ (b.limit hk)).1,oRhs,b.sub hc hv (i := 0) (r := k-1) (by omega),
    b.bump_kids hk,List.map_singleton,cnt,if_pos (b.bumpA hk),sumN_single rfl]
  unfold high
  rw [Nat.sub_add_cancel hk]; exact sf_ot (high_ot k (j+1))

end Block

namespace Pattern
variable (h : Pattern M k m) (hc : Cons M ρ)
include h hc

theorem subscript (hj : j < m) : ρ.v (start k j) = natT j := by
  induction j with
  | zero =>
    rw [(hc _ (h.block hj).root_lt).2,vRhs,e1_of_col (h.head hj),if_pos rfl]; rfl
  | succ j ih =>
    have hj' : j < m := by omega
    have b := h.block hj'
    have hp : par M 1 (start k (j+1)) = some (start k j) := by
      rw [start_succ]
      apply b.edge_parent
      rw [← start_succ]; exact (h.block hj).root_lt
    rw [(hc _ (h.block hj).root_lt).2,vRhs,e1_of_col (h.head hj),e2_of_col (h.head hj),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,ih hj',h.edge hj]
    simp only [add_nat,sf_ot (isOT_natT _)]

theorem front_sum (hj : j < m) (hk : 0 < k) :
    sumN (((List.range k).map (offset (start k j))).map (cnt M ρ (start k j))) = high k (j+1) := by
  have b := h.block hj
  have he : col M (offset (start k j) 0) ≠ bump M (start k j) := by
    rw [b.acol hk,bump,e1_of_col (h.head hj)]; simp
  have hv : cnt M ρ (start k j) (offset (start k j) 0) = high k (j+1) := by
    rw [cnt,if_neg he,if_neg (fun g => h.clearFirst hj hk g.1),b.front hc (h.subscript hc hj) hk]
  cases k with
  | zero => omega
  | succ k =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_cons,hv]
    apply sumN_cons_zeros (high_ot _ _)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have ht := Nat.succ_lt_succ (List.mem_range.mp hi)
    have hu := b.upgraded ht
    have hh : topped M (offset (start (k+1) j) (i+1)) = true := by
      rw [topped,b.bump_kids ht]; simp [b.bumpA ht]
    simp [cnt,hu,hh]
theorem evaluate_block {j : Nat} (hk : 0 < k) (hj : j < m) :
    ρ.o (start k j) = out k m j := by
  have b := h.block hj
  rw [(hc _ b.root_lt).1,oRhs,h.subscript hc hj,b.roots,← start_succ,List.map_append]
  by_cases hs : j+1 = m
  · rw [if_neg (by rw [h.len,hs]; exact lt_irrefl _),List.map_nil,List.append_nil,
      h.front_sum hc hj hk,hs]
    exact sf_ot (out_ot _ _ _)
  have hh : j+1 < m := by omega
  have he := evaluate_block hk hh
  have hz : col M (start k (j+1)) ≠ bump M (start k j) := by rw [h.head hh,bump]; simp
  rw [if_pos (h.block hh).root_lt,List.map_singleton,cnt,if_neg hz,
    if_neg (fun h' => h.clearRoot hh h'.1),he,sumN_snoc,h.front_sum hc hj hk,
    sf_ot (isOT_add (high_ot _ _) (out_ot _ _ _))]
  cases k with
  | zero => omega
  | succ k => exact combine k hh
termination_by m-j

end Pattern

theorem child (hk : 0 < k) (m : Nat) :
    evaluate (expand (stem k) (m+1)) = F k (natT (m+1)) := by
  have hs := Gaps.stem_state k
  have ht := Std.exp (m+1) hs.1
  have hn := expand_ne_SRO hs.1 (m+1)
  have h := pattern k (m+1)
  have hc := consistent ht hn
  have hh := h.evaluate_block hc hk (Nat.zero_lt_succ m)
  rw [start_zero] at hh
  have he : (valuation (expand (stem k) (m+1))).o 0 = F k (natT (m+1)) := hh
  have ha := atom hc (h.atomic (by omega)) ht hn (by rw [he]; exact (valid _ _).1)
  exact (ha.value ht hn).trans he

theorem bound (hk : 0 < k) : Remaining.At (stem k) := by
  rw [Remaining.At,(stem_data k).2.2]
  refine ⟨hot _,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [child hk,fseq]
  exact ⟨(F_lt _ (mono (by omega : i < i+2))).le,(valid _ _).2⟩

theorem ready {D : trio.State} (he : D.1 = stem k) (hk : 0 < k) (ih : Earlier D) :
    Snoc.Ready D.1 := by
  obtain ⟨ho,ha,_⟩ := stem_data k
  refine ⟨certify ih ?_ ?_ ?_,?_⟩
  · rw [he,stem_eq]
    exact ⟨List.length_pos_iff.mp (by simp),fun i hi hi' => Mlen_e0_pos (by simpa using hi') hi⟩
  · rw [he,ho]; exact hot _
  · rw [he]; exact bound hk
  rw [he,ha]; exact tw_ot (by decide : isOT wT = true) _

#print axioms stem_data
#print axioms child
#print axioms ready
end Ytosk.Inverse.Strip

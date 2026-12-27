import Inverse.Markers

/-! # The third expansion below SRO. Transport through the outer blocks. -/
namespace Ytosk.Inverse.Third
open T Relation Markers
open Forest (valuation ix)
variable {k n i m : Nat} {x y : T} {M : Mat} {ρ : Valn}

def C (k n m : Nat) := trio.step (B k (n+1)) m
def term (k n m : Nat) := fs (seq k n) (natT m)

private theorem succ_cof : ∀ {t : T}, isSucc t = true → cof t = .succ
  | z,h => by contradiction
  | psi a b z,h => by simp [isSucc,last,one] at h; rw [h.1,h.2]; rfl
  | psi _ _ (psi a b c),h => @succ_cof (psi a b c) h

theorem continuity (hc : cof x = .omega) (i : Nat) :
    cof (tw x i) = .omega ∧ ∀ η, fs (tw x i) η = tw (fs x η) i := by
  induction i with
  | zero => exact ⟨hc,fun _ => rfl⟩
  | succ i ih =>
    have hn : tw x i ≠ z := fun h => by have := ih.1; rw [h,cof] at this; contradiction
    have hs : isSucc (tw x i) = false := by
      by_contra! h
      have := ih.1
      have h' : isSucc (tw x i) = true := by simpa using h
      exact (show Cof.succ ≠ .omega by decide) ((succ_cof h').symm.trans this)
    constructor
    · rw [tw,cof,if_pos rfl,if_neg hn,if_neg (by simp [hs]),ih.1]
    intro η
    rw [tw,fs,if_pos rfl,if_neg hn,if_neg (by simp [hs]),ih.2]; rfl

theorem seq_cof (k n : Nat) : cof (seq k n) = .omega := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : tw (seq k n) (k+1) ≠ z := by rw [tw]; simp
    have hs : isSucc (tw (seq k n) (k+1)) = false := by
      simp [tw,isSucc,last,one,show tw (seq k n) k ≠ z from
        ne_of_gt ((by decide : z < one).trans (tw_ge _ (seq_pos _ _)))]
    rw [seq,F,cof,if_neg hn,if_neg (by simp [hs]),(continuity ih _).1]

theorem term_zero (k m : Nat) : term k 0 m = mulT wT m :=
  fs_succ_arg z one m

theorem term_succ (k n m : Nat) : term k (n+1) m = F k (term k n m) := by
  have hn : tw (seq k n) (k+1) ≠ z := by rw [tw]; simp
  have hs : isSucc (tw (seq k n) (k+1)) = false := by
    simp [tw,isSucc,last,one,show tw (seq k n) k ≠ z from
      ne_of_gt ((by decide : z < one).trans (tw_ge _ (seq_pos _ _)))]
  rw [term,seq,F,fs,if_neg hn,if_neg (by simp [hs]),(continuity (seq_cof _ _) _).1]
  simp only [(continuity (seq_cof _ _) _).2]; rfl

theorem valid (k n m : Nat) : isOT (term k n m) = true ∧ term k n m < seq k n :=
  fs_ot_lt (seq_ot k n).1 ⟨isOT_natT m,by rw [seq_cof]; exact ⟨m,rfl⟩⟩

theorem term_pos (k n m : Nat) : one < term k n (m+1) := by
  cases n with
  | zero =>
    rw [term_zero,mulT]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,by decide⟩))
  | succ n =>
    rw [term_succ]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))

theorem term_mono (k n : Nat) : StrictMono (term k n) := by
  induction n with
  | succ n ih =>
    intro a b h; rw [term_succ,term_succ]; exact F_lt k (ih h)
  | zero =>
    apply strictMono_nat_of_lt_succ
    intro m
    rw [term_zero,term_zero]
    induction m with
    | zero => exact z_lt_psi _ _ _
    | succ m ih => exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ih⟩))


structure Stable (k : Nat) (x : T) : Prop where
  single : Single x
  pos : one < x
  fixed : omega x = x
  outer : isOT (F k x) = true

namespace Stable
variable (d : Stable k x)
include d

theorem tower (i : Nat) : omega (tw x i) = tw x i := by
  cases i with
  | zero => exact d.fixed
  | succ i =>
    have ht := tw_ge i d.pos
    have he : ¬ tw x (i+1) < E0 :=
      (psi_lt_psi.mpr (.inl ((by decide : z < one).trans ht))).not_gt
    rw [tw,omega_big (tw_ot d.single.1 (i+1)) he]; rfl

variable (h : Frame M k)
include h

theorem outD (hc : Cons M ρ) (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 2)
    {m : Nat} (hv : ρ.v (i+1) = tw x m) :
    ρ.o i = tw x (m+1) := by
  have hl : i < width k := by omega
  have he : entry M 2 i = 0 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg hp.ne',if_pos hr]
  have hu : upg M i = some (i+1) := by
    rw [← upg_take _ hi,h.pre]
    exact Mlen_upg_D hi hp hr
  have hv' : ρ.v i = tw x m := by
    rw [(hc i (hl.trans h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_pos rfl,
      h.par1 hl hp,vOpt,h.zero hc,add_z_left,hu]
    simp only [hv]
    have hh : last (tw x m) = tw x m := by
      obtain ⟨a,b,hx⟩ := d.single.2
      rw [hx]; cases m <;> rfl
    rw [hh,sf_ot (tw_ot d.single.1 m)]
  rw [(hc i (hl.trans h.size)).1,oRhs,hv',h.kids hi,chunk,
    Mlen_children_nil (.inr (.inl ⟨hp,hr⟩)),List.map_nil,sumN_nil]
  exact sf_ot (tw_ot d.single.1 (m+1))

theorem subs (hc : Cons M ρ) (hv : ρ.o (width k) = x) :
    ∀ m i, i + 3*m + 2 = width k → 0 < i → ρ.v i = tw x m := by
  have run (m : Nat) (i : Nat) (hi : i + 3*m + 2 = width k) (hp : 0 < i)
      (he : sumN ((children M (i+1)).map ρ.o) = tw x m) :
      ρ.v i = tw x m := by
    have ho := tw_ot d.single.1 m
    have hs : Single (tw x m) := by
      refine ⟨ho,?_⟩
      cases m with
      | zero => exact d.single.2
      | succ m => exact ⟨tw x m,z,rfl⟩
    rw [h.subA hc (by omega) hp (by unfold width at hi; omega),he,d.tower,
      sumN_one_cons_gt hs (tw_ge m d.pos),sumN_single ho,d.tower,sf_ot ho]
  intro m
  induction m with
  | zero =>
    intro i hi hp
    apply run 0 i hi hp
    rw [show i+1 = width k-1 by omega,h.last_kids,List.map_singleton,hv,
      sumN_single d.single.1]; rfl
  | succ m ih =>
    intro i hi hp
    apply run (m+1) i hi hp
    have h1 : i+1+1 < width k := by omega
    rw [h.kids h1,chunk,Mlen_children_AB h1 (by omega) (by unfold width at hi; omega),
      List.map_singleton,d.outD h hc (by omega) (by omega) (by unfold width at hi; omega)
        (ih _ (by omega) (by omega)),sumN_single (tw_ot d.single.1 _)]

theorem argument (hc : Cons M ρ) (hv : ρ.o (width k) = x) :
    sumN ((children M 0).map (cnt M ρ 0)) = tw x (k+1) := by
  have hw : 3 ≤ width k := by unfold width; omega
  have hl : 1+1 < width k := by omega
  have h1 : ρ.o 1 = tw x (k+1) := by
    have hj := d.subs h hc hv k 1 (by unfold width; omega) (by decide)
    rw [(hc 1 (lt_trans (by omega) h.size)).1,oRhs,hj,h.kids hl,chunk,
      Mlen_children_AB hl (by decide) (by decide),List.map_singleton,cnt,
      if_pos (h.bumpA hl (by decide) rfl),sumN_single rfl]
    exact sf_ot (tw_ot d.single.1 (k+1))
  obtain ⟨l,he,ht⟩ := Mlen_children_0 (show 2 ≤ width k by omega)
  have hr : cnt M ρ 0 1 = ρ.o 1 := by
    have hh : col M 1 ≠ bump M 0 := by
      rw [h.col' (by omega),← bump_take M (by omega : 0 < width k),h.pre]
      exact Mlen_bump_root
    have hu : isUpg M 1 ≠ true := by
      rw [h.old (by omega),chunk,ne_eq,Mlen_isUpg]; omega
    rw [cnt,if_neg hh,if_neg (fun g => hu g.1)]
  rw [h.kids (by omega),chunk,he,
    List.map_cons,hr,h1]
  apply sumN_cons_zeros (tw_ot d.single.1 (k+1))
  intro t ht'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨h4,hb,hm⟩ := ht j hj
  have hu : isUpg M j = true := by rw [h.old hb]; exact Mlen_isUpg.mpr (ht j hj)
  have ha : j+1 < width k := by unfold width at *; omega
  have hz : topped M j = true := by
    rw [topped,h.kids ha,chunk,Mlen_children_AB ha (by omega) (by omega)]
    simp [h.bumpA ha (by omega) hm]
  simp [cnt,hu,hz]

theorem result (hc : Cons M ρ) (hv : ρ.o (width k) = x) :
    ρ.o 0 = F k x := by
  rw [(hc 0 (Nat.zero_le _ |>.trans_lt h.size)).1,oRhs,h.zero hc,d.argument h hc hv]
  exact sf_ot d.outer

end Stable

theorem push_root (ha : Forest.Atomic M) (hs : SInvX M) (d : Stable k x)
    (hv : ∀ τ, Cons M τ → τ.o 0 = x) (hc : Cons (push k M) ρ) :
    ρ.o 0 = F k x := by
  have hw := Shift.base hs
  have he := hv _ (Shift.inner hw (Shift.inner (Shift.shift hw)
    (Shift.inner (Shift.shift (Shift.shift hw)) hc)))
  apply d.result (push_frame k ha hs) hc
  simpa [Graft.inside,ix,chunk] using he

theorem stable (k n m : Nat) : Stable k (term k (n+1) (m+1)) := by
  have ho := (valid k (n+1) (m+1)).1
  refine ⟨⟨ho,by rw [term_succ]; exact ⟨_,_,rfl⟩⟩,term_pos _ _ _,?_,?_⟩
  · rw [term_succ] at ho ⊢
    have he : ¬ tw (term k n (m+1)) (k+1) < Om one :=
      (psi_lt_psi.mpr (.inl (tw_ge k (term_pos _ _ _)))).not_gt
    have hl : ¬ F k (term k n (m+1)) < E0 := fun h => he (lt_E0_iff.mp h).2
    unfold F at ho ⊢
    rw [omega_big ho hl]
    have hh : split (tw (term k n (m+1)) (k+1)) (psi (succ z) z z) =
        (tw (term k n (m+1)) (k+1),z) := by
      rw [tw,split,if_neg (show ¬ lt (psi (tw (term k n (m+1)) k) z z) (psi (succ z) z z) = true from he)]; rfl
    rw [hh]; simp only [if_true,app_z_right]
  · rw [← term_succ]; exact (valid _ _ _).1

open Graft

def Moves (M : Mat) : Prop := 2 ≤ M.length ∧
  ∃ r, par M (TRIO.srow M (M.length-1)) (M.length-1) = some r

theorem Moves.graft_step {P : Mat} (h : Moves M) : Moves (graft P M) ∧
    ∀ n, expand (graft P M) n = graft P (expand M n) := by
  obtain ⟨hM,r,hr⟩ := h
  have hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := by
    rintro ⟨h0,h1,h2⟩
    simp [TRIO.srow,h1,h2] at hr
    have := ((par0_spec M).mp hr).2.1
    rw [← entry_eq] at h0
    omega
  have hi : M.length-1 < M.length := by omega
  have hl : (graft P M).length-1 = P.length+(M.length-1) := by rw [len]; omega
  have ht' : TRIO.srow (graft P M) ((graft P M).length-1) = TRIO.srow M (M.length-1) := by
    unfold TRIO.srow
    simp only [hl, ip P, ← entry_eq, p1 hi, p2 hi]; rfl
  have hp : par (graft P M) (TRIO.srow (graft P M) ((graft P M).length-1)) ((graft P M).length-1) =
      some (P.length+r) := by
    rw [ht',hl]
    unfold TRIO.srow at hr ⊢
    split at hr
    · rename_i hb; rw [if_pos hb]; exact (par2 hi).mpr hr
    · rename_i hb; rw [if_neg hb]
      split at hr
      · rename_i ha; rw [if_pos ha]; exact (par1 hi).mpr hr
      · rename_i ha; rw [if_neg ha]; exact (par0 hi).mpr hr
  have hrl := par_lt _ _ _ _ hr
  have hr' : r < M.length := by omega
  let d := if 0 < TRIO.srow M (M.length-1) then
    TRIO.entry M 0 (M.length-1) - TRIO.entry M 0 r else 0
  let e := if 1 < TRIO.srow M (M.length-1) then
    TRIO.entry M 1 (M.length-1) - TRIO.entry M 1 r else 0
  have he (n : Nat) : expand M n = TRIO.gexp M r (M.length-1-r) d e n :=
    expand_eq_gexp _ n hM hz hr
  refine ⟨⟨by rw [len]; omega,_,hp⟩,?_⟩
  intro n
  rw [expand_eq_gexp _ n (by rw [len]; omega) (fun hh => by
    have := hh.1; rw [hl, ip P, ← entry_eq, p0 hi] at this; omega) hp, ht', hl,
    Nat.add_sub_add_left, he]
  simp only [ip P, ← entry_eq, p0 hi,p0 hr',p1 hi,p1 hr',Nat.add_sub_add_right]
  exact gexp (by omega) d e n



theorem push_step (k m : Nat) (h : Moves M) :
    expand (push k M) m = push k (expand M m) := by
  obtain ⟨h₁,e₁⟩ := h.graft_step (P := [])
  obtain ⟨h₂,e₂⟩ := h₁.graft_step (P := [])
  rw [push,shift,h₂.graft_step.2,e₂,e₁]; rfl

theorem B_length (k n : Nat) : (B k n).1.length = width k * n := by
  induction n with
  | zero => rw [B_zero,Nat.mul_zero]; rfl
  | succ n ih => rw [B_succ]; simp [push,shift,len,chunk,ih,Nat.mul_succ,Nat.add_comm]

theorem C_succ (k n m : Nat) : (C k (n+1) m).1 = push k (C k n m).1 := by
  have hs := ((sInvX_std' (B k (n+1)).2.1).resolve_left (B k (n+1)).2.2)
  have hl : 2 ≤ (B k (n+1)).1.length := by rw [B_length,Nat.mul_succ]; unfold width; omega
  have he := (B_atomic k n).2 ((B k (n+1)).1.length-1) (by omega) (by omega)
  have hd := parLast_of hs.e00 hs.r01 hs.r12 (fun h => by rw [e0_of_col h] at he; contradiction)
  change expand (B k (n+1+1)).1 m = _
  rw [B_succ]; exact push_step k m ⟨hl,hd⟩

def First (k : Nat) : Prop :=
  (C k 0 0).1 = [] ∧ ∀ m, Forest.Atomic (C k 0 (m+1)).1 ∧
    ∀ τ, Cons (C k 0 (m+1)).1 τ → τ.o 0 = term k 1 (m+1)

theorem zero_step (h : First k) (n : Nat) : (C k n 0).1 = (B k n).1 := by
  induction n with
  | zero => rw [h.1,B_zero]
  | succ n ih => rw [C_succ,ih,B_succ]

theorem propagate (h : First k) (n m : Nat) :
    Forest.Atomic (C k n (m+1)).1 ∧
    ∀ τ, Cons (C k n (m+1)).1 τ → τ.o 0 = term k (n+1) (m+1) := by
  induction n with
  | zero => exact h.2 m
  | succ n ih =>
    rw [C_succ,term_succ k (n+1)]
    have hs := (C k n (m+1)).2
    exact ⟨Graft.atomic (chunk_atom _),fun _ => push_root ih.1
      ((sInvX_std' hs.1).resolve_left hs.2) (stable _ _ _) ih.2⟩

theorem formula (h : First k) (n m : Nat) :
    evaluate (C k n (m+1)).1 = term k (n+1) (m+1) := by
  have hs := (C k n (m+1)).2
  have hc := Forest.consistent hs.1 hs.2
  obtain ⟨ha,hv⟩ := propagate h n m
  have he := hv _ hc
  have hr := Forest.atom hc ha hs.1 hs.2 (by rw [he]; exact (valid _ _ _).1)
  exact (hr.value hs.1 hs.2).trans he

theorem bounds (h : First k) (n : Nat) : Remaining.At (B k (n+1)).1 := by
  refine ⟨by rw [value]; exact (seq_ot _ _).1,?_⟩
  intro m
  refine ⟨m+2,le_rfl,?_,?_⟩
  · change fs (evaluate (B k (n+1)).1) (natT m) ≤ evaluate (C k n (m+2)).1
    rw [value,formula h]
    exact (term_mono k (n+1) (by omega : m < m+2)).le
  · change evaluate (C k n (m+2)).1 < evaluate (B k (n+1)).1
    rw [formula h,value]; exact (valid _ _ _).2


def span (k : Nat) := 3*k+2
def start (k j : Nat) := j * span k

theorem expanded (k m : Nat) :
    (C k 0 m).1 = TRIO.gexp (Mlen (span k+1)) 0 (span k) 2 1 m := by
  change expand (B k 1).1 m = _
  rw [B_one,chunk,show width k = span k + 1 by unfold width span; omega]
  let L := span k
  have hl : 2 ≤ L := by unfold L span; omega
  have hc : col (Mlen (L+1)) L = (2,1,1) := by
    rw [Mlen_col (by omega)]; simp [bcol,show L ≠ 0 by omega,
      show (L-1)%3 = 1 by unfold L span; omega]
  have hz : col (Mlen (L+1)) 0 = (0,0,0) := Mlen_col (by omega)
  have he : (Mlen (L+1)).length - 1 = L := by simp
  have ht : TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length - 1) = 2 := by
    rw [he]; unfold TRIO.srow; rw [← entry_eq,e2_of_col hc]; rfl
  have hp : par (Mlen (L+1)) (TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length - 1))
      ((Mlen (L+1)).length - 1) = some 0 := by
    rw [ht,he,par,Mlen_par1 (by omega) (by omega),climb,e2_of_col hz,e2_of_col hc]; rfl
  rw [expand_eq_gexp _ m (by simp; omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col hc] at this; contradiction) hp,ht,he]
  simp only [← entry_eq,e0_of_col hc,e1_of_col hc,e0_of_col hz,e1_of_col hz]
  rfl

structure Pattern (M : Mat) (k m : Nat) : Prop where
  len : M.length = start k m
  atCol : ∀ j < m, ∀ q < span k, col M (start k j + q) =
    ((bcol q).1 + j*2,(bcol q).2.1 + j,(bcol q).2.2)

theorem pattern (k m : Nat) : Pattern (C k 0 m).1 k m := by
  rw [expanded]
  have hl : 0 + span k + 1 = (Mlen (span k+1)).length := by simp
  constructor
  · rw [TRIO.gexp_length hl,Nat.zero_add]; rfl
  intro j hj q hq
  have h : TRIO.le1 (Mlen (span k+1)) 0 q := by
    rcases Nat.eq_zero_or_pos q with rfl|hp
    · exact TRIO.le1_refl (by simp)
    have hq' : q < (Mlen (span k+1)).length := by simp; omega
    exact ⟨by simp,hq',.single ((par1_iff _ hq').mp (Mlen_par1 (by omega) hp))⟩
  have he := TRIO.gexp_getD_mir (d0 := 2) (d1 := 1) hl hj hq
  have h' : TRIO.le1 (Mlen (span k+1)) 0 (0+q) := by rwa [Nat.zero_add]
  rw [if_pos h'] at he
  simp only [Nat.zero_add,Nat.mul_one,← entry_eq] at he
  rw [e0_of_col (Mlen_col (by omega : q < span k+1)),
    e1_of_col (Mlen_col (by omega : q < span k+1)),
    e2_of_col (Mlen_col (by omega : q < span k+1))] at he
  exact he

#print axioms push_root
#print axioms bounds
#print axioms pattern
end Ytosk.Inverse.Third

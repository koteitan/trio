import Inverse.VaultHorizontal

/-! # A single extra child after the final group -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

def stem (L : Segment) := [(0,0,0)] ++ tile L
def endAt (L : Segment) := (stem L).length

structure Child (R : Mat) (t : Nat) : Prop where
  nonempty : R ≠ []
  head : col R 0 = (2,t,0)
  higher : ∀ i, 0 < i → i < R.length → 2 < entry R 0 i

structure Frame (L : Segment) (N : Mat) (ρ : Valn) (t : Nat) : Prop where
  atom : Atomic N
  root : col N 0 = (0,0,0)
  tag : col N 1 = (1,1,1)
  extra : col N (endAt L) = (2,t,0)
  size : endAt L < N.length
  parent : par N 0 (endAt L) = some 1
  pv : par N 1 1 = some 0
  kids : children N 0 = [1]
  read : Index.Tag N 0 1 0 L ρ [endAt L]

variable {R : Mat} {t : Nat} {x : T}

theorem frame (h : Placed 0 L) (ch : Child R t) (hc : Cons (stem L ++ R) ρ) :
    Frame L (stem L ++ R) ρ t := by
  let M := stem L ++ R
  let r := endAt L
  have h₁ : col M 1 = (1,1,1) := rfl
  have h₀ : col M 0 = (0,0,0) := rfl
  have h₂ : col M r = (2,t,0) := (Blocks.col_right (stem L) R 0).trans ch.head
  have hr : r = 1+1+(pieces L).length := by simp [r,endAt,stem,tile_eq];omega
  have hl : r+R.length = M.length := (List.length_append ..).symm
  have hg : r < M.length := by rw [← hl];exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ch.nonempty)
  have hv : BandView M (1+1) 2 1 L ρ :=
    Index.band_after (P:=[(0,0,0)]) (Q:=R) (j:=0) (L:=L) rfl h.1 hc (fun _ => e0_of_col ch.head)
  have hx (i : Nat) (hi : r < i) (hh : i < M.length) : 2 < entry M 0 i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [show entry M 0 (r+i) = entry R 0 i from Blocks.ent_right (stem L) R 0 i]
    exact ch.higher _ (by omega) (by omega)
  have hb (i : Nat) (hi : 1 < i) (hh : i < M.length) : 2 ≤ entry M 0 i := by
    rcases lt_trichotomy i r with hi'|rfl|hi'
    · exact hv.past _ hi (by omega)
    · exact (e0_of_col h₂).symm.le
    exact (hx i hi' hh).le
  have ha : Atomic M := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rcases (show 1 ≤ i by omega).eq_or_lt with rfl|hi
    · rw [e0_of_col h₁];decide
    exact (by decide : 0 < 2).trans_le (hb _ hi hi')
  have hp : par M 0 1 = some 0 :=
    (par0_spec _).mpr ⟨by decide,by rw [e0_of_col h₁,e0_of_col h₀];decide,by intros;omega⟩
  have hk : children M 0 = [1] := by
    apply eq_of_sorted_mem _ _ (children_sorted ..) (by simp)
    intro i
    rw [mem_children_iff,List.mem_singleton]
    refine ⟨fun ⟨hi,hq⟩ => ?_,by rintro rfl;exact ⟨by omega,hp⟩⟩
    have ht := par_lt _ _ _ _ hq
    by_contra! hn
    have hu := ((par0_spec _).mp hq).2.2 1 (by decide) (by omega)
    rw [e0_of_col h₁] at hu
    have := hb i (by omega) hi;omega
  have hp' : par M 1 1 = some 0 := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col h₀,e1_of_col h₁];decide)]
  have ht : Index.Tag M 0 1 0 L ρ [r] := by
    refine ⟨by omega,h₁,hp',hv,?_,.inr ⟨r,rfl,e2_of_col h₂⟩⟩
    have hw := Index.tag_kids (j:=0) hv h₁ hr hg.le le_rfl
      (fun h => (lt_irrefl _ h).elim) (fun _ => e0_of_col h₂) hx
    rw [if_pos hg] at hw
    exact hw
  have hpar := (mem_children_iff.mp (show r ∈ children M 1 by rw [ht.kids];simp)).2
  exact ⟨ha,h₀,h₁,h₂,hg,hpar,hp',hk,ht⟩

def wrap (L : Segment) (x : T) := psi z (psi (unit L) x z) z

theorem Frame.eval (f : Frame L N ρ t) (h : Placed 0 L) (hs : standard N)
    (hc : Cons N ρ) (he : ρ.o (endAt L) = x) (ho : isOT (wrap L x) = true) :
    evaluate N = wrap L x := by
  have hm : ρ.v 0 = z := by
    rw [(hc _ (List.length_pos_iff.mpr f.atom.1)).2,vRhs,e1_of_col f.root,if_pos rfl]
  have hh : ρ.v 1 = unit L := by rw [f.read.subscript hc hm rfl h,add_z_left]
  have hx : cnt N ρ 1 (endAt L) = x := by
    have hn : col N (endAt L) ≠ bump N 1 := by rw [f.extra,bump];simp
    rw [cnt,if_neg hn,if_neg (fun h => Index.noUpgrade (e2_of_col f.extra) h.1),he]
  have hy : ρ.o 1 = psi (unit L) x z := by
    rw [(hc _ f.read.lt).1,oRhs,hh,f.read.kids,List.map_append,
      Layers.zero_prefix f.read.zeros,List.map_singleton,hx,sumN_single (isOT_arg (isOT_arg ho))]
    exact sf_ot (isOT_arg ho)
  have htop : topped N 1 = false := by rw [topped,f.read.kids];simp [f.extra,bump]
  have hn : col N 1 ≠ bump N 0 := by rw [f.tag,bump,e1_of_col f.root];simp
  have hv : ρ.o 0 = wrap L x := by
    rw [(hc _ (List.length_pos_iff.mpr f.atom.1)).1,oRhs,hm,f.kids,List.map_singleton,
      cnt,if_neg hn,if_neg (by simp [htop]),hy,sumN_single (isOT_arg ho)]
    exact sf_ot ho
  exact (Forest.atom hc f.atom hs.1 hs.2 (by rw [hv];exact ho)).value hs.1 hs.2 |>.trans hv

#print axioms frame
#print axioms Frame.eval
end Tags
end Ytosk.Inverse.Vault

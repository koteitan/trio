import Inverse.VaultSplit

/-! # The new child of the last marker feeds both the tower and its own summand -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

def pos (k : Nat) := span k-1
def endAt (k : Nat) (L : Segment) := (Groups.chain k L).length
def wrap (k : Nat) (L : Segment) (x : T) := psi z (app (high L k 1) (psi (unit L) x z)) z

structure Frame (k : Nat) (L : Segment) (N : Mat) (ρ : Valn) (t : Nat) : Prop where
  initial : Initial N k
  extra : col N (endAt k L) = (2,t,0)
  size : endAt k L < N.length
  parent : par N 0 (endAt k L) = some (pos k)
  root : par N 0 (pos k) = some 0
  kids : list N 0 (pos k) N.length = [pos k]
  read : Index.Tag N 0 (pos k) 0 L ρ [endAt k L]

theorem frame (d : Placed k L) (ch : Child R t) (hc : Cons (Groups.chain k L ++ R) ρ) :
    Frame k L (Groups.chain k L ++ R) ρ t := by
  let M := Groups.chain k L ++ R
  let p := pos k
  let r := endAt k L
  have hp0 : 0 < p := by unfold p pos span;omega
  have hlen : (base k).length = p := size_base k
  have hs : M.take p = base k := by
    rw [show M = base k ++ (tile L ++ R) by rw [← List.append_assoc,← split],← hlen,List.take_left]
  have h₀ : col M 0 = (0,0,0) := by
    rw [← col_take M hp0,hs,base,Mlen_col (show 0 < span k-1 from hp0)];rfl
  have h₁ : col M p = (1,1,1) := by
    rw [show M = base k ++ (tile L ++ R) by rw [← List.append_assoc,← split],← hlen]
    exact Blocks.col_right _ (tile L ++ R) 0
  have h₂ : col M r = (2,t,0) := (Blocks.col_right (Groups.chain k L) R 0).trans ch.head
  have hr : r = p+1+(pieces L).length := by
    simp [r,endAt,split,Vault.Tags.tile_eq,hlen];omega
  have hl : r+R.length = M.length := (List.length_append ..).symm
  have hg : r < M.length := by
    rw [← hl];exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ch.nonempty)
  have hv : BandView M (p+1) 2 1 L ρ := by
    rw [← hlen]
    exact Index.band_after (P:=base k) (Q:=R) (j:=0) (L:=L) (by rw [← show base k ++ tile L =
       base k ++ (0*2+1,0+1,1)::Groups.band (0*2+2) (0+1) L from rfl,← split])
       d.1 hc (fun _ => e0_of_col ch.head)
  have hx (i : Nat) (hi : r < i) (hh : i < M.length) : 2 < entry M 0 i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [show entry M 0 (r+i) = entry R 0 i from Blocks.ent_right (Groups.chain k L) R 0 i]
    exact ch.higher _ (by omega) (by omega)
  have hb (i : Nat) (hi : p < i) (hh : i < M.length) : 2 ≤ entry M 0 i := by
    rcases lt_trichotomy i r with hi'|rfl|hi'
    · exact hv.past _ hi (by omega)
    · exact (e0_of_col h₂).symm.le
    exact (hx i hi' hh).le

  have ha : Atomic M := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rcases lt_trichotomy i p with hu|rfl|hu
    · rw [← entry_take _ _ hu,hs];exact Mlen_e0_pos hu hi
    · exact (e0_of_col h₁).symm.le
    exact (by decide : 0 < 2).trans_le (hb _ hu hi')
  have hp : par M 0 p = some 0 :=
    (par0_spec _).mpr ⟨hp0,by rw [e0_of_col h₁,e0_of_col h₀];decide,
      fun i hi hi' => by rw [e0_of_col h₁];exact ha.2 i hi (by omega)⟩
  have hk : list M 0 p M.length = [p] := by
    apply eq_of_sorted_mem _ _ (sorted ..) (by simp)
    intro i
    rw [mem,List.mem_singleton]
    refine ⟨fun ⟨⟨hi,hq⟩,ht,_⟩ => ?_,by rintro rfl;exact ⟨⟨by omega,hp⟩,le_rfl,by omega⟩⟩
    by_contra! hn
    have hu := ((par0_spec _).mp hq).2.2 _ hp0 (by omega)
    rw [e0_of_col h₁] at hu
    have := hb i (by omega) hi;omega
  have hp' : par M 1 p = some 0 := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col h₀,e1_of_col h₁];decide)]
  have ht : Index.Tag M 0 p 0 L ρ [r] := by
    refine ⟨by omega,h₁,hp',hv,?_,.inr ⟨r,rfl,e2_of_col h₂⟩⟩
    have hw := Index.tag_kids (j:=0) hv h₁ hr hg.le le_rfl
      (fun h => (lt_irrefl _ h).elim) (fun _ => e0_of_col h₂) hx
    rw [if_pos hg] at hw
    exact hw
  have hpar := (mem_children_iff.mp (show r ∈ children M p by rw [ht.kids];simp)).2
  exact ⟨start_at ha rfl,h₂,hg,hpar,hp,hk,ht⟩

theorem Frame.eval (f : Frame k L N ρ t) (h : Placed k L) (hk : 0 < k)
    (hs : standard N) (hc : Cons N ρ) (he : ρ.o (endAt k L) = x)
    (ho : isOT (wrap k L x) = true) : evaluate N = wrap k L x := by
  have hm := f.initial.zero hc
  have hh := subscript h f.read hc hm
  have hi := isOT_app_right (isOT_arg ho)
  have hx : cnt N ρ (pos k) (endAt k L) = x := by
    have hn : col N (endAt k L) ≠ bump N (pos k) := by rw [f.extra,bump];simp
    rw [cnt,if_neg hn,if_neg (fun h => Index.noUpgrade (e2_of_col f.extra) h.1),he]
  have hy : ρ.o (pos k) = psi (unit L) x z := by
    rw [(hc _ f.read.lt).1,oRhs,hh,f.read.kids,List.map_append,
      Layers.zero_prefix f.read.zeros,List.map_singleton,hx,sumN_single (isOT_arg hi)]
    exact sf_ot hi
  have htop : topped N (pos k) = false := by rw [topped,f.read.kids];simp [f.extra,bump]

  have hn : col N (pos k) ≠ bump N 0 := by rw [f.read.atCol,bump,e1_of_col f.initial.head];simp
  have hv : ρ.o 0 = wrap k L x := by
    rw [(hc _ (List.length_pos_iff.mpr f.initial.atom.1)).1,oRhs,hm,f.initial.split_children,
      show span k-1 = pos k from rfl,f.kids,List.map_append,List.map_singleton,cnt,if_neg hn,
      if_neg (by simp [htop]),hy,sumN_snoc,f.initial.leading h hk hc hh,add_eq_app (isOT_arg ho),
      sf_ot (isOT_arg ho)]
    exact sf_ot ho
  exact ((atom hc f.initial.atom hs.1 hs.2 (by rw [hv];exact ho)).value hs.1 hs.2).trans hv

#print axioms frame
#print axioms Frame.eval
end Ytosk.Inverse.Incline


import Inverse.VaultHighTape

/-! # At positive height the first tag is upgraded, the following ones are counted -/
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

namespace Horizontal
open Vault.Tags (PlainAt first cons lengths tile_eq)
variable {X : List Segment}

theorem raw (he : N = Groups.chain k L ++ tape X) (d : Placed k L) (hk : 0 < k)
    (hd : Valid k X) (hc : Cons N ρ) :
    ∃ l, (children N 0).map (cnt N ρ 0) = l ++ X.map (fun K => Om (unit K)) ∧
      sumN l = high L k 1 := by
  have ha := clean he d hd hc
  rw [split] at he
  have hp : 0 < (base k).length := by rw [size_base];unfold span;omega
  have hh := tag he d hc ha hp
  have h₁ := subscript d hh hc (ha.init.zero hc)
  have hu : isUpg N (base k).length = true := by
    rw [size_base]
    exact ha.init.upgraded (by unfold span;omega) (by unfold span;omega) (by unfold span;omega)
  have ht : topped N (base k).length = true := by
    rw [topped,hh.kids,List.append_nil]
    split
    · rfl
    rename_i hq
    simp [hh.bump (List.mem_of_getLast? hq)]
  have hz : cnt N ρ 0 (base k).length = z := by simp [cnt,ht,hu]
  have h₂ := (lengths he).1
  have hr := read he hd hc ha (hp.trans h₂) (by rw [size_base] at h₂;exact h₂)
  rw [ha.init.split_children,← size_base,roots he d hc ha hp,List.map_append,List.map_cons,hz,hr]
  refine ⟨(children (base k) 0).map (cnt N ρ 0) ++ [z],by rw [List.append_assoc,List.singleton_append],?_⟩
  rw [size_base] at h₁
  rw [sumN_snoc,ha.init.leading d hk hc h₁,add_z_right,sf_ot (high_ot d _ _)]

theorem append (he : N = Groups.chain k L ++ tape X) (d : Placed k L) (hk : 0 < k)
    (hd : Valid k X) (hs : standard N) (hx : X.map (fun K => Om (unit K)) = summands x)
    (ho : isOT (psi z (app (high L k 1) x) z) = true) :
    evaluate N = psi z (app (high L k 1) x) z := by
  have hc := consistent hs.1 hs.2
  apply evaluate_of (clean he d hd hc).init.atom hs ho
  obtain ⟨l,hl,he⟩ := raw he d hk hd hc
  rw [Snoc.arg,hl,hx,← he]
  exact Graft.fold (by rw [he];exact isOT_arg ho)

def matrix (k : Nat) (L : Segment) := Groups.chain k L ++ [(2,0,0)]
def term (k : Nat) (L : Segment) := wrap k L one

theorem value (d : Placed k L) (hk : 0 < k) (hs : standard (matrix k L)) :
    evaluate (matrix k L) = term k L := by
  have hc := consistent hs.1 hs.2
  have ch : Child [(2,0,0)] 0 := ⟨by decide,rfl,by intro i hi hi';simp at hi';omega⟩
  have f : Frame k L (matrix k L) (valuation (matrix k L)) 0 := frame d ch hc
  have hl : endAt k L + 1 = (matrix k L).length := by rw [matrix,List.length_append];rfl
  apply f.eval (x:=one) d hk hs hc _ (valid d hk (.inl rfl))
  rw [(hc _ f.size).1,oRhs,(hc _ f.size).2,vRhs,e1_of_col f.extra,if_pos rfl,children_last_nil hl]
  rfl

theorem floor (h : Placed k L) (hs : standard (matrix k L)) : Badge.Floor 2 (pieces L) := by
  rw [matrix,split] at hs
  have hv := Index.band_after (P:=base k) (Q:=[(2,0,0)]) (j:=0) (L:=L) rfl h.1
    (consistent hs.1 hs.2) (fun _ => rfl)
  intro i hi
  have hh := hv.past ((base k).length+1+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)
  let A := base k ++ [(1,1,1)]
  have he : base k ++ tile L = A ++ pieces L := by simp [A,tile_eq]
  have hl : (base k).length+1+i < (base k ++ tile L).length := by simp [tile_eq];omega
  change 2 ≤ entry (base k ++ tile L ++ [(2,0,0)]) 0 ((base k).length+1+i) at hh
  rw [← entry_take _ _ hl,List.take_left,he,show (base k).length+1 = A.length by simp [A]] at hh
  exact hh.trans_eq (Blocks.ent_right A _ 0 i)

theorem expansion (h : Placed k L) (hs : standard (matrix k L)) (n : Nat) :
    expand (matrix k L) (n+1) = Groups.chain k L ++ tape (List.replicate n L) := by
  have he (i : Nat) : (List.range i).flatMap (fun _ => tile L) = tape (List.replicate i L) := by
    unfold tape
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.range_succ,List.flatMap_append,List.replicate_succ',List.flatMap_append,ih]
      rfl
  rw [matrix,split,tile_eq,Vault.Tags.repeat_mark (d:=1) (r:=0) _ (floor h hs)]
  rw [← tile_eq,he,List.replicate_succ,cons,List.append_assoc]

#print axioms append
#print axioms expansion
end Horizontal
end Ytosk.Inverse.Incline


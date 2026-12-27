import Inverse.VaultFreeCap

/-! # The value and the fundamental sequence of an interior diagonal -/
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

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

namespace Cap
variable (hq : quiet P) (ha : Atomic P)
  (he : N = P ++ tile L ++ [(2,1,0)]) (hn : standard N)
  (ho : isOT (wrap (Snoc.arg P) (unit L) (Om one)) = true)

def seq (b u : T) := gam z (app b (psi u (Om one) z))

theorem advance {u : T} (hp : z < u) (n : Nat) : seq b u (n+1) = wrap b u (seq b u n) := by
  rw [seq,gam,fs_app _ (by simp),fs,if_neg (by decide : Om one ≠ z),
    if_neg (by decide : ¬isSucc (Om one) = true),show cof (Om one) = .big z from rfl]
  simp only [show lt z u = true from hp,if_true]
  rfl

theorem limit {u : T} (hp : z < u) (n : Nat) :
    cof (wrap b u (Om one)) = .omega ∧ fs (wrap b u (Om one)) (natT n) = seq b u (n+1) := by
  have hh : app b (psi u (Om one) z) ≠ z := fun h => by have := (app_eq_z h).2;contradiction
  have hc : cof (app b (psi u (Om one) z)) = .big z := by
    rw [cof_app _ (by simp)]
    exact cof_psi_pass (by decide) (by decide) hp
  refine ⟨?_,fs_psi_diag hh hc (lt_irrefl' _) n⟩
  rw [wrap,cof,if_neg hh,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl

include d hq ha he hn ho
theorem link : evaluate N = wrap (Snoc.arg P) (unit L) (Om one) := by
  let r := (P++tile L).length
  let ρ := valuation N
  have hc : Cons N ρ := consistent hn.1 hn.2
  have h₀ : col N 0 = (0,0,0) := Principal.head (⟨N,hn⟩ : trio.State)
  have f := view d hq ha he hc h₀
  have hl : r+1 = N.length := by rw [he,List.length_append];rfl
  have ht : col N r = (2,1,0) := by rw [he];exact Blocks.col_right _ [(2,1,0)] 0
  have hv : ρ.v 0 = z := by
    rw [(hc _ (List.length_pos_iff.mpr f.atomic.1)).2,vRhs,e1_of_col h₀,if_pos rfl]
  have hx : cnt N ρ P.length r = Om one := by
    have hne : col N r ≠ bump N P.length := by rw [ht,bump];simp
    rw [cnt,if_neg hne,if_neg (fun h => Index.noUpgrade (e2_of_col ht) h.1)]
    rw [(hc _ (by omega : r < N.length)).1,oRhs,(hc _ (by omega : r < N.length)).2,vRhs,
      e1_of_col ht,e2_of_col ht,if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl,upg,
      if_pos (.inr (.inr hl)),show par N 1 r = some 0 from f.link,vOpt,hv,children_last_nil hl]
    rfl
  have hu := subscript d f.parse hc hv
  have hi := isOT_app_right (isOT_arg ho)
  have hy : ρ.o P.length = psi (unit L) (Om one) z := by
    rw [(hc _ f.parse.lt).1,oRhs,hu,f.parse.kids,List.map_append,
      Layers.zero_prefix f.parse.zeros,List.map_singleton,hx,sumN_single (isOT_arg hi)]
    exact sf_ot hi
  have htop : topped N P.length = false := by rw [topped,f.parse.kids];simp [-List.length_append,show col N (P++tile L).length = _ from ht,bump]
  have hne : col N P.length ≠ bump N 0 := by rw [f.parse.atCol,bump,e1_of_col h₀];simp
  have hp : N.take P.length = P := by rw [he,List.append_assoc,List.take_left]
  have hp' : standard P := hp ▸ Sibling.take (i:=P.length) hn
  apply evaluate_of f.atomic hn ho
  rw [Snoc.arg,children_split hp,List.map_append,f.roots,List.map_singleton,
    Graft.prefix_terms f.boundary hp hn.1 hn.2 hp'.1 hp'.2,cnt,if_neg hne,if_neg (by simp [htop]),
    show (valuation N).o P.length = _ from hy,sumN_snoc]
  exact (congrArg sf (add_eq_app (isOT_arg ho))).trans (sf_ot (isOT_arg ho))

#print axioms link
end Cap
end Free
end Projection
end Ytosk.Inverse.Incline

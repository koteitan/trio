import Inverse.VaultFamily

/-! # Descent below a variable bound in a position under 220 -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)
open Spire (Single Path)
set_option maxHeartbeats 3500000
namespace Entry
variable {V : Nat → Mat}

open Spire (higher_data ctx inner_ot)
variable {F : T → T} {c' : Scope (d+1)}

theorem higher (h : Spire.Path (d+1) A e F) (hc : Open c' (F (Om (idx (r+1)))))
    (ih : Smaller (F (Om (idx (r+1))))) :
    c'.win (A ++ [(e,r+2,0)]) (F (Om (idx (r+1)))) := by
  intro P b s hb hs ho
  let M := A ++ [(e,r+2,0)]
  let x := F (Om (idx (r+1)))
  let D : trio.State := ⟨P ++ c'.part M,hs⟩
  have hw : Spire.Single (d+1) M x := h.fill ((Word.nil (e+1)).single (r+1))
  obtain ⟨ha,_,hr⟩ := c'.data s hw.pre hs ho
  have he : D.1 = c'.leftM P ++ A ++ [(e,r+2,0)] := by
    rw [List.append_assoc];exact ctx _ _ _
  obtain ⟨hx,hl,hf⟩ := higher_data (r:=r) h (B:=c'.leftM P) (c'.loc s.seed.atomic) (he ▸ D.2)
  rw [← he] at hl hf
  have hg := c'.lim b (h.ne _) hx
  have hh (n : Nat) : Covered P (expand D.1 (n+1)) (fs (c'.val b x) (natT n)) := by
    obtain ⟨L,hL,hw'⟩ := hf n
    rw [← ctx] at hL
    have hv := omega_ot (inner_ot c' (b:=b) (x:=x) ho) hx n
    have hu := ih hv.1 hv.2 hw'
    have ht : standard (P ++ c'.part L) := hL ▸ (show standard (expand D.1 (n+1)) from (trio.step D _).2)
    have hot := (omega_ot (show isOT (c'.val b x) = true from ho) (hg 0).1 n).1
    rw [(hg n).2] at hot ⊢
    rw [hL]
    have hh := hu c' (hc.lower hv.2.le) s hb ht hot
    exact ⟨hh.seed.tree,hh.range⟩
  have ht := Levels.offset (D:=D) ha.1 hr (hg 0).1 hl (fun i => (hh i).1)
  have hseed := c'.seed s hw.pre ht
  refine ⟨hseed,Low.Range.step hs ha.1 (Low.Range.seed hseed.seed) ?_⟩
  rintro (_|n)
  · intro E he hp hu
    exact (hh 0).2 E he hp (fun h => hu (TRIO.seqlex_trans hl h))
  exact (hh n).2

theorem cap_case (h : Spire.Path (d+1) A e F) (hc : Open c' (F (Om one))) (ih : Smaller (F (Om one))) :
    c'.win (A ++ [(e,1,0)]) (F (Om one)) := by
  intro P b s hb hs ho
  have hpre := (h.fill ((Word.nil (e+1)).single 0)).pre
  have hv : isOT (c'.F (F (Om one))) = true :=
    isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho)))
  have hh := hpre.read (March.empty (d+1)) (by rw [app_z_right];exact c'.inner hv)
  rw [List.append_nil,app_z_right] at hh
  have hr := c'.read hh hv
  have hbig := h.big (by decide : Om one ≠ z) (by decide)
  have hn := h.ne (Om one)
  have hg := c'.big hn (hbig z).1
  have he : cap (c'.leftM P ++ A) e = P ++ c'.part (A ++ [(e,1,0)]) := by
    rw [cap,ctx,List.append_assoc]
  rw [← he] at hs ⊢
  refine c'.f.diagonal s (c'.pos hn) (hg z).1 hr he
    (h.located (B:=c'.leftM P) (c'.loc s.seed.atomic)) hs ho ?_
  intro M x ht hst hot
  have hm : (c'.leftM P ++ A) ++ liftBy e M = P ++ c'.part (A ++ liftBy e M) := by
    rw [ctx,List.append_assoc]
  rw [hm] at hst ⊢
  rw [(hg x).2,(hbig x).2] at hot ⊢
  have hx : isOT (F x) = true := inner_ot c' (b:=b) (x:=F x) hot
  exact ih hx (h.mono (val_lt_Om1 (Tower.val ht))) (h.fill (.ground ht)) c' (hc.lower (h.mono (val_lt_Om1 (Tower.val ht))).le) s hb hst hot

theorem moving (h : Spire.Path (d+1) A e F) (hc : Open c' (F x)) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (ih : Smaller (F x)) :
    c'.win (A ++ liftBy e M) (F x) := by
  intro P b s hb hs ho
  let D : trio.State := ⟨P ++ c'.part (A ++ liftBy e M),hs⟩
  have hpre := (h.fill (.ground ht)).pre
  have hr := (c'.data s hpre hs ho).2.2
  obtain ⟨hx,hco⟩ := Tower.limit_cof ht hm hz
  have hl := h.seq hx hco
  have hv := c'.lim b (h.ne x) (hl 0).1
  have he (N : Mat) : P ++ c'.part (A ++ liftBy e N) = c'.leftM P ++ A ++ liftBy e N := by
    rw [ctx,List.append_assoc]
  have hh : Scheme.Solved P (Covered P) D (c'.val b (F x)) := by
    refine Scheme.moving_solved ⟨h.pos,(hv 0).1,?_⟩ ht hm hz (he _) hr
      (fun _ _ _ h _ => h.1)
    intro n N hn
    have hi := omega_ot ht.data.2.2.ot hco (n+1)
    let B : trio.State := ⟨N,hn.data.1,hn.data.2.1⟩
    have hlt : BMRank.rank B < BMRank.rank ht.cut.last := (Woods.tree_lt hn ht).mpr hi.2
    have hs' : standard (P ++ c'.part (A ++ liftBy e N)) := by
      rw [he];exact Woods.down e h.pos _ ((he M) ▸ hs) hlt.le
    have ht' := (omega_ot (show isOT (c'.val b (F x)) = true from ho) (hv 0).1 (n+1)).1
    rw [(hv _).2,(hl _).2] at ht' ⊢
    rw [← he]
    have hu := ih (inner_ot c' ht') (h.mono hi.2) (h.fill (.ground hn))
    have hh := hu c' (hc.lower (h.mono hi.2).le) s hb hs' ht'
    exact ⟨hh.seed.tree,hh.range⟩
  have hseed := c'.seed s hpre hh.1
  refine ⟨hseed,?_⟩
  intro B hc' hp hu
  rcases (Criterion.lex_le (A:=B) (B:=D) hu).eq_or_lt with e'|e'
  · rw [Common.injective e']
    exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hseed.seed.argOT⟩
  obtain ⟨C,h₁,_,_,h',_⟩ := hh.2 B hc'.1 hp e'
  exact h'.2 B hc' hp (Criterion.not_lex h₁)

#print axioms moving
#print axioms higher
#print axioms cap_case
end Entry
end Ytosk.Inverse.Vault


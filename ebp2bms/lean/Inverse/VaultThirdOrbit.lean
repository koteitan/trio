import Inverse.VaultThirdCopy

/-! # Reduction of third-row expansion to iteration on one term -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


def valid (M : Mat) (ρ : Valn) (i : Nat) :=
  isOT (ρ.o i) && isOT (ρ.v i) &&
    decide ((nzs ((children M i).map (cnt M ρ i))).Pairwise (fun a b => b ≤ a))

def front (D : Mat) (x : T) :=
  let p := D.length-1
  (List.range p).all (valid D (Socket.run D p x (2*D.length)))

def start (M : Mat) := (valuation (expand M 2)).o (M.length-1)

def advance (M : Mat) (r : Nat) (x : T) :=
  transport M r (M.length-1) (Pivot.read (lower M) r x)

def point (M : Mat) (r n : Nat) := (advance M r)^[n] (start M)

theorem valid_iff : valid M ρ i = true ↔ ValidAt M ρ i := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,ValidAt,cvals,and_assoc]

namespace Cut
variable (h : Cut N p)
include h

theorem front_iff :
    front (N.take (p+1)) ((valuation N).o p) = true ↔
      ∀ i, i < p → ValidAt N (valuation N) i := by
  let D := N.take (p+1)
  let σ := Socket.run D p ((valuation N).o p) (2*D.length)
  have hs := Sibling.take (i:=p+1) h.std
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨q,hq,hl⟩ := compress_rank hr
  have hh : D.length = p+1 := by unfold D;rw [List.length_take,Nat.min_eq_left h.size]
  have hz : entry D 2 p = 0 := by unfold D;rw [entry_take _ _ (by omega),h.zero]
  have he (i) (hi : i < p) : σ.o i = (valuation N).o i ∧ σ.v i = (valuation N).v i := by
    have hv := Socket.determines hh hz h.partial_read hq hi (2*D.length)
    have hb : i < D.length := by omega
    exact ⟨hv.1 (hl _ hb true),hv.2 (hl _ hb false)⟩
  unfold front
  dsimp only
  rw [show (N.take (p+1)).length - 1 = p by change D.length - 1 = p;omega]
  change (List.range p).all (valid D σ) = true ↔ _
  simp only [List.all_eq_true,List.mem_range,valid_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have hcnt (j) (hj : j ∈ children D i) : cnt D σ i j = cnt N (valuation N) i j := by
    rw [h.cnt_eq hi hj]
    have hl' : j < D.length := (mem_children hj).2
    have hg : σ.o j = (valuation N).o j := by
      rcases (show j ≤ p by omega).eq_or_lt with rfl|h'
      · exact Socket.at_root ..
      exact (he j h').1
    simp [cnt,hg]
  unfold ValidAt cvals
  rw [(he i hi).1,(he i hi).2,List.map_congr_left hcnt,h.kids hi]
end Cut

def Good (M : Mat) := Good3 M (valuation M)

namespace Case
variable (h : Case M r L)
include h

theorem step_iff (hn : 2 ≤ n) (hg : Good (expand M n)) :
    (valuation (expand M (n+1))).o (r+L) =
      advance M r ((valuation (expand M n)).o (r+L)) ∧
    (Good (expand M (n+1)) ↔ front (lower M) ((valuation (expand M (n+1))).o (r+L)) = true) := by
  obtain ⟨he,hv⟩ := h.copied hn hg
  have ht := h.len
  have hp := h.pos
  constructor
  · rw [he,h.read hn (by omega : r < r+L),advance,show M.length-1 = r+L by omega]
  have hn' : 2 ≤ n+1 := by omega
  have hh := (h.cut hn').front_iff
  rw [h.first hn'] at hh
  rw [hh]
  constructor
  · intro hh i hi
    have hi' := hi.trans (h.cut hn').size
    exact ⟨hh.ot_o i hi',hh.ot_v i hi',hh.dec i hi'⟩
  intro hf
  have ha (i) (hi : i < (expand M (n+1)).length) : ValidAt _ (valuation (expand M (n+1))) i :=
    (lt_or_ge i (r+L)).elim (hf i) (fun he => hv i he hi)
  exact ⟨fun i hi => (ha i hi).1,fun i hi => (ha i hi).2.1,fun i hi => (ha i hi).2.2⟩

theorem orbit (hg : Good (expand M 2)) (n : Nat) :
    (∀ i, i ≤ n → front (lower M) (point M r i) = true) ↔
      (∀ i, i ≤ n → Good (expand M (i+2)) ∧
        (valuation (expand M (i+2))).o (r+L) = point M r i) := by
  constructor
  · intro hf i hi
    induction i with
    | zero =>
      have ht := h.len
      exact ⟨hg,by simp [point,start,show M.length-1 = r+L by omega]⟩
    | succ i ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      obtain ⟨hu,hv⟩ := h.step_iff (by omega : 2 ≤ i+2) ha
      have he : (valuation (expand M (i+3))).o (r+L) = point M r (i+1) := by
        rw [hu,hb,point,point,Function.iterate_succ_apply']
      exact ⟨hv.mpr (by rw [he];exact hf _ hi),he⟩
  intro hf i hi
  obtain ⟨ha,hb⟩ := hf i hi
  have hn : 2 ≤ i+2 := by omega
  have hh := (h.cut hn).front_iff
  rw [h.first hn,hb] at hh
  apply hh.mpr
  intro j hj
  have hl := hj.trans (h.cut hn).size
  exact ⟨ha.ot_o j hl,ha.ot_v j hl,ha.dec j hl⟩

theorem formula (ha : Atomic M) (hg : Good (expand M 2)) (n : Nat)
    (hf : ∀ i, i ≤ n → front (lower M) (point M r i) = true) :
    evaluate (expand M (n+2)) = Pivot.read (lower M) 0 (point M r n) := by
  rw [h.value ha (by omega : 2 ≤ n+2),((h.orbit hg n).mp hf n le_rfl).2]

#print axioms step_iff
#print axioms orbit
#print axioms formula
end Case
end Ytosk.Inverse.ThirdRow

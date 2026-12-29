import Ytosk.V3ASibCopy1
import Inverse.VaultReturnLastRise

/-! # View any matched raised return as a prefix of a guarded block expansion -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical

theorem take_guard (h : t ≤ M.length) (hu : u < t) :
    TRIO.le1 (M.take t) i u ↔ TRIO.le1 M i u := by
  have ha (b c) (hl : c ≤ u) : Anc0 (M.take t) b c ↔ Anc0 M b c :=
    anc0_congr_le (B:=u) (fun _ _ => par_take M 0 _ (by omega : _ < t)) hl
  have hl : u < (M.take t).length := by rw [List.length_take];omega
  by_cases path : Anc0 M i u
  case neg => exact iff_of_false (fun e => path ((ha _ _ le_rfl).mp (row_one e))) (fun e => path (row_one e))
  rw [le1_window hl ((ha _ _ le_rfl).mpr path),le1_window (hu.trans_le h) path]
  have := path.le
  constructor
  · intro h' b hb hb' ne
    have := hb'.le
    simpa only [entry_take M 1 (by omega : i < t),entry_take M 1 (by omega : b < t)] using
      h' b ((ha _ _ hb'.le).mpr hb) ((ha _ _ le_rfl).mpr hb') ne
  intro h' b hb hb' ne
  have := hb'.le
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
  exact h' b ((ha _ _ hb'.le).mp hb) ((ha _ _ le_rfl).mp hb') ne

structure Mirror (M : Mat) (i d r q n : Nat) : Prop where
  len : i+d+1 = M.length
  width : 0 < d
  path : Anc0 M i (i+d)
  depth : entry M 0 (i+d) = entry M 0 i+q
  count : 2 ≤ n
  deeper : 0 < q
  rise : 0 < r
  guard : TRIO.le1 M i (i+d)
  zero : entry M 2 i = 0

theorem Heart.mirror (h : Heart M i (i+d) r) (pos : 0 < r) (hn : 2 ≤ n) :
    Mirror (M.take (i+d+1)) i d r (entry M 0 (i+d)-entry M 0 i) n := by
  have := h.guard.2.1
  have := h.before
  have := anc0_e0_lt h.path h.before.ne
  refine ⟨by rw [List.length_take];omega,by omega,?_,?_,hn,by omega,pos,
    (take_guard (by omega) (by omega)).mpr h.guard,by rw [entry_take M 2 (by omega),h.zero]⟩
  · exact (anc0_congr_le (B:=i+d) (fun _ _ => par_take M 0 _ (by omega : _ < i+d+1)) le_rfl).mpr h.path
  rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
  omega


theorem Mirror.prefix_eq {B : Mat} (f : Mirror B i d r q n)
    (base : B.take (i+d) = M.take (i+d))
    (diff : q = entry M 0 (i+d)-entry M 0 i)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length)
    (ht : t ≤ (n-1)*d) :
    (TRIO.gexp B i d q r n).take (i+d+t) = M.take (i+d+t) := by
  let N := TRIO.gexp B i d q r n
  let P := TRIO.gexp B i d q r (n-1)
  have hN : N.length = i+n*d := TRIO.gexp_length f.len
  have hP : P.length = i+(n-1)*d := TRIO.gexp_length f.len
  have hn := f.count
  have hd := f.width
  have eq : n*d = (n-1)*d+d := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have part : N.take (i+(n-1)*d) = P := ASib.gexp_take_prev f.len hd (by omega)
  suffices ∀ u, u ≤ t → N.take (i+d+u) = M.take (i+d+u) from this t le_rfl
  intro u
  induction u with
  | zero => intro _;exact (gexp_take_x f.len (by omega : 1 ≤ n)).trans base
  | succ u ih =>
    intro hu
    have old := ih (by omega)
    have earlier : P.take (i+u+1) = M.take (i+u+1) := by
      have hh := congrArg (List.take (i+u+1)) old
      simp only [List.take_take,min_eq_left (by omega : i+u+1 ≤ i+d+u)] at hh
      rw [← part,List.take_take,min_eq_left (by omega)]
      exact hh
    have guard : TRIO.le1 P i (i+u) ↔ TRIO.le1 M i (i+u) := by
      rw [← take_guard (by omega : i+u+1 ≤ P.length) (by omega),earlier,take_guard (by omega) (by omega)]
    have ent (b) : entry P b (i+u) = entry M b (i+u) := by
      rw [← entry_take P b (by omega : i+u < i+u+1),earlier,entry_take M b (by omega)]
    have col' : col N (i+d+u) = col M (i+d+u) := by
      have he := col_copy2 f.len hd f.path f.depth hn f.deeper f.rise f.guard (by omega : u < (n-1)*d)
      change col N _ = (entry P 0 _+q,entry P 1 _ + (if TRIO.le1 P i (i+u) then r else 0),entry P 2 _) at he
      rw [he,match' u (by omega),heartCol,ent,ent,ent,if_congr guard rfl rfl,diff]
    rw [← Nat.add_assoc,List.take_succ_eq_append_getElem (by omega : i+d+u < N.length),
      List.take_succ_eq_append_getElem (by omega : i+d+u < M.length),old,
      ← col_getElem' (by omega : i+d+u < N.length),← col_getElem' (by omega : i+d+u < M.length),col']

#print axioms Mirror.prefix_eq


#print axioms Heart.mirror
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

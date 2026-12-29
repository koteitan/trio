import Inverse.VaultReturnInnerStrict

/-! # A new term must expose a child in the original left row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem LayerGap.direct_drop (hs : standard M) (gap : LayerGap M x y t)
    (left : x+t ∈ children M x) (path : Anc0 M y (y+t)) :
    y+t ∈ children M y ∧ ¬ (entry M 1 y < entry M 1 (y+t) ∧ entry M 2 (y+t) = 1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := gap.last
  have := gap.pos
  have := X.r0p _ _ (mem_children_iff.mp left).2
  have := X.r1s _ _ (mem_children_iff.mp left).2
  have := X.z2 (x+t)
  obtain ⟨k,hk,ha⟩ := child_toward path (by omega) gap.room
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = y+t := by
    by_contra h
    have := anc0_e0_lt ha h
    omega
  have := gap.drop (by omega) 0 gap.pos (anc0_of_child left)
  simp only [Nat.add_zero] at this
  exact ⟨hk,by omega⟩

variable {e : T}

theorem InnerEnd.extra (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r t P)
    (win : Outrun (P ++ [w]) (kids (M.take (a+t)) a))
    (eq : kids M a = kids (M.take (a+t)) a ++ e::R) :
    kids (M.take (y+t)) y = kids (M.take (a+t)) a ∧
      ∃ z' S, P ++ [w] = kids (M.take (y+t)) y ++ z'::S ∧ z' ≤ e := by
  have lose := last.lost
  rw [eq] at lose
  obtain ⟨same,len,next⟩ := win.extra lose
  rw [List.take_append_of_le_length len] at same
  have := v.before
  have := v.size
  have old := short_row hs hv v.pos (by omega : y+t < M.length)
  have equal : kids (M.take (y+t)) y = kids (M.take (a+t)) a := by
    have sa := (h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt hr))
    apply undo_fixed (h.sub _ hy ((h.rank _ hy).1.trans hr)) (h.sub _ last.size sa) v.ge
      (fun _ he => (old.1 _ he).1) _ _ (v.rows t v.pos le_rfl).symm
    · intro d hd
      rw [← same] at hd
      exact (last.sorted.1 _ (List.mem_append_left _ (List.mem_of_mem_take hd))).1
    rw [← same,List.map_take,v.fixed]
  exact ⟨equal,by rwa [equal]⟩



theorem StrictWindow.undo (hs : standard M) (hv : Prior M)
    (start : StrictWindow M x b y t) (pos : 1 < u) (le : u ≤ t)
    (same : kids (M.take b) x = kids (M.take (y+u)) y ++ R) :
    kids (M.take (x+u)) x = kids (M.take (y+u)) y := by
  have := start.len
  have := start.before
  have key := (start.rows _ pos le).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega] at key
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u ≤ b) start.size.le x
  simp only [Divergence.kids,es,key,List.map_append,List.map_map] at same ⊢
  apply List.map_congr_left
  intro c hc
  apply start.equal pos le c hc
  obtain ⟨D,F,eq⟩ := List.append_of_mem hc
  simp only [eq,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at same
  exact (prefix_slot same (by simp)).2

structure InnerOpening (M : Mat) (x b a u c m : Nat) : Prop where
  left : Opened M x (x+m) (x+u)
  prefixEq : kids (M.take (x+u)) x = kids (M.take (a+u)) a
  tall : Tall ((valuation M).v a) ((valuation (M.take b)).o (x+m))
  order : (valuation (M.take b)).o (x+m) ≤ (valuation M).o c
  seen : c ∈ CL M a
  high : entry M 1 a < entry M 1 c
  top : entry M 2 c = 1
  slot : ∃ R, CL M a = CL (M.take (a+u)) a ++ c::R ∧
    kids M a = kids (M.take (a+u)) a ++ ((c::R).map (valuation M).o)

theorem InnerNew.opened (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (nw : InnerNew M a u P w) :
    ∃ c m, InnerOpening M x b a u c m := by
  have := start.len
  have := start.rightLen
  have := start.size
  have := gap.pos
  have := gap.room
  have path := last.path.move last.toVisit
  have prior : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le path.rank)
  obtain ⟨c,S,slot,same,big,active⟩ := nw.extra
  have mem : c ∈ CL M a := by simp [slot]
  obtain ⟨high,top⟩ := large_shape H h hh prior (path.rank.trans_lt small) last.size last.heart.bottom mem big
  have left := anc_between start.active (x+u) (by omega) (by omega)
  obtain ⟨d,hd,ha⟩ := child_toward left (by omega) (by omega)
  have old : d < x+u := by
    refine ha.le.lt_of_ne ?_
    rintro rfl
    obtain ⟨hc,hn⟩ := gap.direct_drop H.std hd active
    have late : a+u ≤ c := by
      by_contra! lt
      have he := cl_earlier hc mem lt
      have ord := cl_sorted M a
      rw [slot] at ord
      exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ he _ List.mem_cons_self)
    have he := t_child_col (sInvXJ_std H.std.1 H.std.2).1 (mem_children_iff.mp (cl_mem_children mem)).2
      (mem_children (cl_mem_children mem)).2 top high hc late
    exact hn ⟨high.trans_eq (e1_of_col he).symm,(e2_of_col he).trans top⟩
  obtain ⟨mid,bot⟩ := start.left.high _ hd (by omega)
  obtain ⟨eq,z',R,er,low⟩ := v.extra H.std hv h (by omega) small last nw.win
    (by rw [List.map_cons] at same;exact same)
  obtain ⟨T',whole⟩ := path.sublist
  rw [whole,er,List.append_assoc,List.append_assoc,List.cons_append] at front
  have undo := start.undo H.std hv v.long len front
  rw [← undo] at front
  obtain ⟨hide,seen⟩ := opening H.std hv (by omega) start.size front hd old ha (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (mem_children hd).1.le
  have f : Opened M x (x+m) (x+u) := ⟨hd,old,mid,bot,hide,seen⟩
  obtain rfl := f.slot H.std hv (by omega) start.size front
  exact ⟨c,m,f,undo.trans eq,(last.tall _ (by rw [er];simp)).2,low,mem,high,top,S,slot,same⟩


#print axioms InnerNew.opened
#print axioms StrictWindow.undo
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

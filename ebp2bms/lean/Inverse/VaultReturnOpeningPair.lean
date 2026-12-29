import Inverse.VaultReturnOpeningMap

/-! # A new high term after a shift must come from the very same child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w : T} {S : List Nat}

structure OpeningPair (M : Mat) (x a y u m : Nat) : Prop where
  left : Opened M x (x+m) (x+u)
  high : entry M 1 (a+m) = entry M 1 a + 1
  top : entry M 2 (a+m) = 1
  child : a+m ∈ children M a
  hidden : a+m ∉ CL (M.take (a+u)) a
  counted : a+m ∈ CL M a
  index : (valuation (M.take (a+u))).v (a+m) = (valuation (M.take y)).v (x+m)
  bound : (valuation M).v a < (valuation (M.take y)).v (x+m)
  order : (valuation (M.take y)).o (x+m) ≤ (valuation M).o (a+m)

theorem FinalReplay.paired (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (gap : HeartGap M (d+s) a (r+1) u)
    (win : Outrun (P ++ [w]) (kids (M.take (a+u)) a))
    (slot : CL M a = CL (M.take (a+u)) a ++ b::S)
    (same : kids M a = kids (M.take (a+u)) a ++ ((b::S).map (valuation M).o))
    (big : LargeAt ((valuation M).v a) ((valuation M).o b)) :
    ∃ m, b = a+m ∧ OpeningPair M (d+s) a (d+t+1) u m := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have := v.len
  have hl : d+t+1 < M.length := by omega
  have all := last.path.move last.toVisit
  have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le all.rank)
  have hr := all.rank.trans_lt ctx.small
  have mem : b ∈ CL M a := by simp [slot]
  have new : b ∉ CL (M.take (a+u)) a := by
    have ord := cl_sorted M a
    rw [slot] at ord
    exact fun h' => lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ h' _ List.mem_cons_self)
  obtain ⟨e,child,old,path,high,bot⟩ := new_deep H hv h hh prev hr last.heart.bottom
    v.finish.toFit gap (rise.branch H.std hz) (by omega) mem new big
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (mem_children child).1.le
  have hy : j+s < M.length := by omega
  obtain ⟨_,z',R,he,le⟩ := v.extra H.std hv h hy ctx.small last win
    (by rw [List.map_cons] at same;exact same)
  obtain ⟨T',total⟩ := all.sublist
  rw [he,List.append_assoc,List.cons_append] at total
  obtain ⟨hidden,seen⟩ := opening H.std hv v.len hl total child old path (by omega)
  have f : Opened M (d+s) (d+s+m) (d+s+u) := ⟨child,old,high,bot,hidden,seen⟩
  obtain rfl := f.slot H.std hv v.len hl total
  have tall := (last.tall _ (by rw [he];simp : (valuation (M.take (d+t+1))).o (d+s+m) ∈ P ++ [w])).2
  have lo := tall.above
  have st := Sibling.take (i:=d+t+1) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (by rw [List.length_take];omega :
    d+s+m < (M.take (d+t+1)).length),lev_psi] at lo
  have eqv := v.open_index_eq H hv h hh ctx rise eq last f total lo
  obtain ⟨hc,hn⟩ := v.finish.hidden H.std hv f
  obtain ⟨mid,top⟩ := v.target.high _ hc (by omega)
  obtain ⟨mid',top'⟩ := large_shape H h hh prev hr last.size last.heart.bottom mem big
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp (cl_mem_children mem)).2
  have := X.r1s _ _ hp
  have col' : col M (a+m) = col M b := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp hc).2,
      mid,top,top',show entry M 1 b = entry M 1 a+1 by omega]
  have eb := first_hidden H hv h hh hr ctx.lower all.rank hc mid (by omega) gap.size hn same slot
    col' (by rw [eqv];exact (f.above H.std hv v.len hl).trans_le le)
  subst b
  exact ⟨m,rfl,f,mid,top,hc,hn,mem,eqv,lo,le⟩


#print axioms FinalReplay.paired
end Ytosk.Inverse.Extension.Walk.Ranked.Cut

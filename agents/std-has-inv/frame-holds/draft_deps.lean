import Ytosk.V3KAG2Prefix
import Ytosk.V3LBT0B
/-! Which fields of `Inv3V3` / `FrameV3` are used by the live theorems (those reachable from the two top theorems),
and by which theorems. -/
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : List Name := [`Ytosk.V3Main.SeedPF.translation_order_res30,
    `Ytosk.V3Main.SeedPF.translation_surj_res39]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet.toList do
        if (`Ytosk).isPrefixOf c && !seen.contains c then stack := c :: stack
  let I := `Ytosk.WfExQ1.Inv3V3
  let F := `Ytosk.WfExQ2.FrameV3
  let targets : List Name := [I ++ `adsx, I ++ `aus, I ++ `tplosx, I ++ `tploq, I ++ `auw0, I ++ `trigs, I ++ `tplon,
    I ++ `adn0, I ++ `tp1, I ++ `tp1w, I ++ `casesOn, I ++ `rec, I ++ `recOn, I ++ `mk,
    F ++ `adsx, F ++ `aus, F ++ `tplosx, F ++ `tploq, F ++ `auw0, F ++ `trigs, F ++ `tplon, F ++ `adn0,
    F ++ `casesOn, F ++ `rec, F ++ `mk,
    `Ytosk.WfExQ2.HFrameV3, `Ytosk.WfExQ2.FrameAtN, `Ytosk.TP1LeafG, `Ytosk.TP1WLeafG, `Ytosk.TP1C, `Ytosk.TP1WC,
    `Ytosk.WfQnE2.AbsDSX, `Ytosk.AbsUS, `Ytosk.WfQnE2.TPLoSX, `Ytosk.WfExQ1.TPLoQ, `Ytosk.AbsUW0, `Ytosk.TrigS0,
    `Ytosk.TPLoN, `Ytosk.AbsDN0]
  for t in targets do
    let mut us : Array Name := #[]
    for n in seen.toList do
      if let some ci := env.find? n then
        if ci.getUsedConstantsAsSet.contains t then us := us.push n
    IO.println s!"{t} exists={(env.find? t).isSome} live={seen.contains t} users({us.size})={us.toList.take 40}"
  IO.println s!"total {seen.size}"

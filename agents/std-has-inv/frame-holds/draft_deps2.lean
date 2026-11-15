import Ytosk.V3KAG2Prefix
import Ytosk.V3LBT0B
/-! Second check: primitive projections (`Expr.proj`) out of `Inv3V3` / `FrameV3` in the live theorems
(`getUsedConstantsAsSet` does not see them), and the live users of the hypothesis-level consumers. -/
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
  let mut cnt := 0
  for n in seen.toList do
    if let some ci := env.find? n then
      let es := match ci.value? with
        | some v => [ci.type, v]
        | none => [ci.type]
      for e in es do
        let found := e.find? fun s => match s with
          | .proj sn _ _ => sn == I || sn == F
          | _ => false
        if let some (.proj sn idx _) := found then
          cnt := cnt + 1
          IO.println s!"PROJ in {n}: {sn} field {idx}"
  IO.println s!"primitive projections found: {cnt}"
  let targets : List Name := [`Ytosk.WfQnA18.t1_main_vlocSX3, `Ytosk.WfQnH3.hW_of_TP1_0, `Ytosk.WfQnE2.hADζX_of_absDSX,
    `Ytosk.hAUζ_of_absUS, `Ytosk.WfQnH3.tplB_of_tpLoSX, `Ytosk.V3Main.qn_carrierV3, `Ytosk.tp1C_of_ph3cG,
    `Ytosk.tp1WC_of_ph3cG, `Ytosk.rwc_tp1, `Ytosk.base_tp1]
  for t in targets do
    let mut us : Array Name := #[]
    for n in seen.toList do
      if let some ci := env.find? n then
        if ci.getUsedConstantsAsSet.contains t then us := us.push n
    IO.println s!"{t} live={seen.contains t} users({us.size})={us.toList.take 30}"
  IO.println s!"total {seen.size}"

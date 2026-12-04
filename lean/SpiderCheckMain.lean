import SpiderCheck.Check
open SpiderSide
def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  IO.println s!"patterns {patterns.length}, pattern keys {patSet.size}, dataOK = {dataOK ()}"
  out.flush
  let t1 ← IO.monoMsNow
  if args.contains "build" then
    IO.println s!"windows {(windowSet ()).size}"
    let t2 ← IO.monoMsNow
    IO.println s!"built in {(t2 - t1) / 1000} s"
    out.flush
  let t2 ← IO.monoMsNow
  IO.println s!"certOK = {certOK ()}"
  let t3 ← IO.monoMsNow
  IO.println s!"certOK evaluated in {(t3 - t2) / 1000} s"

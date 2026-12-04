/-
The side lemma of the Spider: the finite check, as a program.
24 Nov 2026. No Mathlib here: this file is compiled and run.

A line is (h, s): rings below h visited, ring h not, ring h+1 visited iff s. A window is the 17 lines
-8..8 around the Spider, heights relative to the Spider's ring. Index i of the list is line i - 8.
-/
import Std
import SpiderCheck.Data

-- keep `windowSet ()` from being computed when the module is loaded
set_option compiler.extract_closed false

namespace SpiderSide

abbrev Ln := Int × Bool

def visited (l : Ln) (r : Int) : Bool := decide (r < l.1) || (l.2 && r == l.1 + 1)

/-- The 20 moves (rings out, lines clockwise) in the order the rule prefers them: lowest ring first,
then the most clockwise. -/
def moveOrder : List (Int × Int) :=
  [(-2, 2), (-2, 1), (-2, 0), (-2, -1), (-2, -2), (-1, 2), (-1, 1), (-1, -1), (-1, -2), (0, 2), (0, -2),
   (1, 2), (1, 1), (1, -1), (1, -2), (2, 2), (2, 1), (2, 0), (2, -1), (2, -2)]

/-- Landing on ring `r` of a line: defined for a gap of 0 or 1 only. -/
def land (l : Ln) (r : Int) : Option Ln :=
  if r == l.1 then some (if l.2 then l.1 + 2 else l.1 + 1, false)
  else if r == l.1 + 1 && !l.2 then some (l.1, true)
  else none

/-- Line `i` (-8..8) of a window. -/
def lineAt (v : List Ln) (i : Int) : Ln := v.getD (i + 8).toNat (0, false)

def pick (v : List Ln) : Option (Int × Int) :=
  moveOrder.find? fun m => !visited (lineAt v m.2) m.1

/-- Heights relative to the first line. -/
def rel (xs : List Ln) : List Ln :=
  match xs with
  | [] => []
  | x :: _ => xs.map fun l => (l.1 - x.1, l.2)

def shift (o : Int) (xs : List Ln) : List Ln := xs.map fun l => (l.1 - o, l.2)

/-- A line as a number below 64 when -16 ≤ h ≤ 15. -/
def code (l : Ln) : Nat := (l.1 + 16).toNat * 2 + (if l.2 then 1 else 0)
def uncode (c : Nat) : Ln := ((c / 2 : Nat) - 16, c % 2 == 1)
def key (xs : List Ln) : Nat := xs.foldl (fun k l => k * 64 + code l) 0
def unkeyAux : Nat → Nat → List Ln → List Ln
  | 0, _, acc => acc
  | n + 1, k, acc => unkeyAux n (k / 64) (uncode (k % 64) :: acc)
/-- The list of `n` lines with key `k`. -/
def unkey (n k : Nat) : List Ln := unkeyAux n k []

/-- The 1,102 patterns of 7 consecutive lines: (height relative to the first line, flag). -/
def patterns : List (List Ln) := patternKeys.map (unkey 7)

/-- The pattern set as keys. -/
def patSet : Std.HashSet Nat := patterns.foldl (fun s p => s.insert (key p)) {}
/-- A run of 7 lines (heights relative to its first) is a pattern. -/
def inS (r : List Ln) : Bool := patSet.contains (key r) && unkey 7 (key r) == r

/-- From the first six lines of a pattern to the possible seventh. -/
def idxR : Std.HashMap Nat (List Ln) :=
  patterns.foldl (fun m p => let k := key (p.take 6); m.insert k (p.getD 6 (0, false) :: m.getD k [])) {}
/-- From the last six lines of a pattern, relative to the first of the six, to the possible line before. -/
def idxL : Std.HashMap Nat (List Ln) :=
  patterns.foldl (fun m p =>
    let k := key (rel (p.drop 1)); let h1 := (p.getD 1 (0, false)).1
    m.insert k ((-h1, (p.getD 0 (0, false)).2) :: m.getD k [])) {}

/-- Lines that may follow six lines `six` clockwise: full heights. -/
def nextR (six : List Ln) : List Ln :=
  match six with
  | [] => []
  | x :: _ => (idxR.getD (key (rel six)) []).map fun l => (x.1 + l.1, l.2)
/-- Lines that may precede six lines `six`. -/
def nextL (six : List Ln) : List Ln :=
  match six with
  | [] => []
  | x :: _ => (idxL.getD (key (rel six)) []).map fun l => (x.1 + l.1, l.2)

/-- The windows one step can lead to from window `v` (17 lines), for every way the patterns allow the
further lines to continue. `none`: trapped, a gap of 2 or more, or a newly static run that is no pattern. -/
def succs (v : List Ln) : Option (List (List Ln)) :=
  match pick v with
  | none => none
  | some (o, c) =>
    match land (lineAt v c) o with
    | none => none
    | some nl =>
      let v' := v.set (c + 8).toNat nl
      if c == 0 then some [shift o v']
      else if c == 1 then
        if inS (rel (v'.take 7)) then
          some ((nextR (v'.drop 11)).map fun l9 => shift o (v'.drop 1 ++ [l9]))
        else none
      else if c == 2 then
        if inS (rel (v'.take 7)) && inS (rel ((v'.drop 1).take 7)) then
          some ((nextR (v'.drop 11)).flatMap fun l9 =>
            (nextR (v'.drop 12 ++ [l9])).map fun l10 => shift o (v'.drop 2 ++ [l9, l10]))
        else none
      else if c == -1 then
        if inS (rel (v'.drop 10)) then
          some ((nextL (v'.take 6)).map fun l9 => shift o (l9 :: v'.take 16))
        else none
      else
        if inS (rel (v'.drop 10)) && inS (rel ((v'.drop 9).take 7)) then
          some ((nextL (v'.take 6)).flatMap fun l9 =>
            (nextL (l9 :: v'.take 5)).map fun l10 => shift o (l10 :: l9 :: v'.take 15))
        else none

/-- A window as two 64-bit numbers (9 and 8 lines, 6 bits each). Nothing is proved about this
encoding: wherever a key is used, the check also tests that it decodes back to the window. -/
abbrev WKey := UInt64 × UInt64
def code64 (l : Ln) : UInt64 := (l.1 + 16).toNat.toUInt64 * 2 + (if l.2 then 1 else 0)
def uncode64 (c : UInt64) : Ln := (((c / 2).toNat : Int) - 16, c % 2 == 1)
def pack (xs : List Ln) : UInt64 := xs.foldl (fun k l => k * 64 + code64 l) 0
def unpackAux : Nat → UInt64 → List Ln → List Ln
  | 0, _, acc => acc
  | n + 1, k, acc => unpackAux n (k / 64) (uncode64 (k % 64) :: acc)
def wkey (w : List Ln) : WKey := (pack (w.take 9), pack (w.drop 9))
def unwkey (k : WKey) : List Ln := unpackAux 9 k.1 [] ++ unpackAux 8 k.2 []

/-- `w` is the window with a key in `W`. -/
def inSet (W : Std.HashSet WKey) (w : List Ln) : Bool := W.contains (wkey w) && unwkey (wkey w) == w

/-- Build the set of window keys reachable from the seed. `none` if some window fails or cannot be keyed. -/
partial def buildLoop (todo : Array WKey) (i : Nat) (W : Std.HashSet WKey) : Option (Std.HashSet WKey) :=
  if h : i < todo.size then
    match succs (unwkey todo[i]) with
    | none => none
    | some ws =>
      let step := ws.foldl (fun (acc : Option (Array WKey × Std.HashSet WKey)) w =>
        match acc with
        | none => none
        | some (td, W) =>
          let k := wkey w
          if unwkey k == w then
            if W.contains k then some (td, W) else some (td.push k, W.insert k)
          else none) (some (todo, W))
      match step with
      | none => none
      | some (td, W) => buildLoop td (i + 1) W
  else some W

/-- The set of windows reachable from the seed, as keys. A function of `()` so that it is computed only
when the check runs. -/
def windowSet (_ : Unit) : Std.HashSet WKey :=
  let k := wkey seed
  (buildLoop #[k] 0 (({} : Std.HashSet WKey).insert k)).getD {}

/-- A window is in the set. -/
def inW (w : List Ln) : Bool := inSet (windowSet ()) w

/-- The check of one window: every window it can lead to is in `W`. -/
def good (W : Std.HashSet WKey) (k : WKey) : Bool :=
  match succs (unwkey k) with
  | none => false
  | some ws => ws.all (inSet W)

/-- The check for a given set: the seed is in it, and every window of it passes. -/
@[noinline] def certOKWith (W : Std.HashSet WKey) : Bool :=
  inSet W seed && W.toList.all (good W)

/-- The whole check. The set is built once and handed over. -/
def certOK (_ : Unit) : Bool := certOKWith (windowSet ())

/-- Facts about the pattern tables that the proof uses; finite, evaluated like `certOK`. -/
def dataOK (_ : Unit) : Bool :=
  patSet.toList.all (fun k => patterns.contains (unkey 7 k)) &&
  patterns.all (fun p => p.length == 7 &&
    (idxR.getD (key (p.take 6)) []).contains (p.getD 6 (0, false)) &&
    (idxL.getD (key (rel (p.drop 1))) []).contains (-(p.getD 1 (0, false)).1, (p.getD 0 (0, false)).2))

end SpiderSide

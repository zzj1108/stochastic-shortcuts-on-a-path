import Lean
open Lean
namespace Shortcuts.Cert
/-- Produce literal base-2²⁰ digits. The kernel independently verifies every hint
against the distance formula in CacheCheck before using it. -/
macro "columnHints%" n:num a:num b:num : term => do
  let size:=n.getNat
  let left:=a.getNat
  let right:=b.getNat
  let dist (i j : Nat) := i-j+(j-i)
  let cols := (List.range size).map fun y =>
    (List.range size).foldl (fun code x =>
      let d:=min (dist x y) (min (dist x left+1+dist right y) (dist x right+1+dist left y))
      (code <<< 20)+d) 0
  let terms : Array (TSyntax `term) := cols.toArray.map fun v=>⟨Syntax.mkNumLit (toString v)⟩
  `([$[$terms],*])
/-- Shared matrices for the plain path, the unit digit and the triangular mask. -/
macro "gridHint%" n:num kind:num : term => do
  let size:=n.getNat
  let k:=kind.getNat
  let code := (List.range size).foldl (fun bits x =>
    (List.range size).foldl (fun bits y =>
      let d:=if k=0 then x-y+(y-x) else if k=1 then 1 else if x<y then 1048575 else 0
      (bits <<< 20)+d) bits) 0
  return ⟨Syntax.mkNumLit (toString code)⟩
end Shortcuts.Cert

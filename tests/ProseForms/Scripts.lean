import Leanify.Math
import Leanify.Segment

open Leanify

-- Ungrouped scripts share a base. Parentheses make the power itself the base.
example : Math.parseFormula [.id w!"T", .sym 94, .digit 0, .sym 95, .id w!"q"] =
    some (.sup (.sub (.id w!"T") (.id w!"q")) (.num 0)) := rfl

example : Math.parseFormula [.sym 40, .id w!"T", .sym 94, .digit 0, .sym 41, .sym 95, .id w!"q"] =
    some (.sub (.sup (.id w!"T") (.num 0)) (.id w!"q")) := rfl

namespace Boundaries
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def countSegments (pre body : Codes) : Option Nat := do
  let ts ← lex (← macrosOf pre) body
  let (ss, st) := segBlock 0 ts {}
  return ss.length + (segFinish st).length
example : countSegments w!"\\def\\env{align*}" w!"Then \\begin{\\env}\\label{a}x=0\\end{\\env}." = some 1 := rfl
example : countSegments w!"\\def\\env{align*}\\def\\env{equation}" w!"Then \\begin{\\env}x=0\\end{\\env}." = none := rfl
example : countSegments [] w!"Then $x=3.14.$ Thus $x>0$." = some 2 := rfl

end Boundaries

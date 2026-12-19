import Leanify.Math

open Leanify

-- Ungrouped scripts share a base. Parentheses make the power itself the base.
example : Math.parseFormula [.id w!"T", .sym 94, .digit 0, .sym 95, .id w!"q"] =
    some (.sup (.sub (.id w!"T") (.id w!"q")) (.num 0)) := rfl

example : Math.parseFormula [.sym 40, .id w!"T", .sym 94, .digit 0, .sym 41, .sym 95, .id w!"q"] =
    some (.sub (.sup (.id w!"T") (.num 0)) (.id w!"q")) := rfl

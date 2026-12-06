import Leanify.Library.Build

/-! # Vocabulary: hyperbolic functions

`\sinh`, `\cosh` and `\tanh` of a real number, and their inverses `\operatorname{arsinh}`,
`\operatorname{arcosh}` and `\operatorname{artanh}` (also written `arcsinh`, `arccosh`,
`arctanh`). The field is data alone: each symbol is a constant whose Lean meaning is a
declaration of Mathlib, named in `constLean`. Nothing else says what the symbols mean, and no
Lean code is written for the field: a new field of this kind is a list of symbols, types and
names.

Two of the inverses have a domain: `\operatorname{arcosh}` on `[1, ∞)` and
`\operatorname{artanh}` on `(-1, 1)`. Mathlib's functions have values outside
(`Real.arcosh 0 = 0`, `Real.artanh 2 = log √3`, through the absolute value inside the
logarithm); the domain keeps an article from using them. -/

namespace Leanify.Hyperbolic
open Build

/-- `[1, ∞)`. -/
def fromOne : Tm := predR fun x => le (num 1) x
/-- `(-1, 1)`. -/
def openBall : Tm := predR fun x => and (lt (neg (num 1)) x) (lt x (num 1))

def vocab : Vocab where
  consts := [.real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real]
  constNames := [w!"\\sinh", w!"\\cosh", w!"\\tanh", w!"\\operatorname{arsinh}",
    w!"\\operatorname{arcosh}", w!"\\operatorname{artanh}"]
  constLean := [w!"Real.sinh", w!"Real.cosh", w!"Real.tanh", w!"Real.arsinh", w!"Real.arcosh",
    w!"Real.artanh"]
  modules := [w!"Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    w!"Mathlib.Analysis.SpecialFunctions.Arsinh", w!"Mathlib.Analysis.SpecialFunctions.Arcosh",
    w!"Mathlib.Analysis.SpecialFunctions.Artanh"]
  symbols := [
    { sym := w!"\\sinh", ty := .real ⟶ .real, const := some 0,
      doc := "the hyperbolic sine (Mathlib `Real.sinh`)" },
    { sym := w!"\\cosh", ty := .real ⟶ .real, const := some 1,
      doc := "the hyperbolic cosine (Mathlib `Real.cosh`)" },
    { sym := w!"\\tanh", ty := .real ⟶ .real, const := some 2,
      doc := "the hyperbolic tangent (Mathlib `Real.tanh`)" },
    { sym := w!"arsinh", ty := .real ⟶ .real, const := some 3,
      doc := "`\\operatorname{arsinh}`: the inverse hyperbolic sine (Mathlib `Real.arsinh`)" },
    { sym := w!"arcsinh", ty := .real ⟶ .real, const := some 3,
      doc := "`\\operatorname{arcsinh}`: as `arsinh`" },
    { sym := w!"arcosh", ty := .real ⟶ .real, const := some 4, doms := [some fromOne],
      doc := "`\\operatorname{arcosh}`: the inverse hyperbolic cosine, on `[1, ∞)` (Mathlib `Real.arcosh`)" },
    { sym := w!"arccosh", ty := .real ⟶ .real, const := some 4, doms := [some fromOne],
      doc := "`\\operatorname{arccosh}`: as `arcosh`" },
    { sym := w!"artanh", ty := .real ⟶ .real, const := some 5, doms := [some openBall],
      doc := "`\\operatorname{artanh}`: the inverse hyperbolic tangent, on `(-1, 1)` (Mathlib `Real.artanh`)" },
    { sym := w!"arctanh", ty := .real ⟶ .real, const := some 5, doms := [some openBall],
      doc := "`\\operatorname{arctanh}`: as `artanh`" }]

end Leanify.Hyperbolic

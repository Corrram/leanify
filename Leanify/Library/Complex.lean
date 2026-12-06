import Leanify.Library.Build

/-! # Vocabulary: the complex numbers

A field that declares a type of its own, `ℂ`, and says what notation means on it, as
Python's classes do with `__add__`: every method below is a constant, interpreted in
Mathlib by `Leanify.Complex.model` (`Leanify/Library/ComplexModel.lean`).

* `\mathbb{C}` (as a domain, `z\in\mathbb{C}`) and `complex number`;
* functions of a complex variable: `entire function`, `holomorphic` (on the domain of the
  signature `f\colon U\to\mathbb{C}`, or `on $U$`), `bounded`, `constant`, `nonconstant`; sets
  of complex numbers: `subset of $\mathbb{C}$`, `open`, `connected`, `domain in $\mathbb{C}$`;
* `f'` of a function of a complex variable: the complex derivative (Mathlib `deriv`, the `d`
  with `HasDerivAt f d z`), on the domain of the signature;
* `polynomial with complex coefficients`, `complex polynomial` (Mathlib `Polynomial ℂ`
  evaluated), `with a root in $U$`, `with a zero in $U$`, `with a root` (`with a complex
  root`), `without zeros`;
* complex numbers `nonzero`, `real` (`Im z = 0`), `of modulus $r$` (`with modulus $r$`);
* `\mathrm{i}`, the imaginary unit (also a bare `i` that the article does not name);
* a real number where a complex number is expected (`1+z`): `(x : ℂ)`;
* `z+w`, `z-w`, `zw`, `z/w` (defined for `w\ne0`), `-z`, `z^n` (for a natural number
  `n`), `|z|` (the modulus `‖z‖`), `\overline{z}` and `\bar z` (the conjugate),
  `\operatorname{Re}`, `\Re`, `\operatorname{Im}`, `\Im`, `\exp` and `e^{z}`
  (`Complex.exp`), `\cos` and `\sin` (`Complex.cos`, `Complex.sin`), and finite sums and products `\sum_{k=a}^{b}`, `\prod_{k=a}^{b}`;
* the Riemann zeta function of a complex number, `\zeta(s)` for `s\ne1` (Mathlib
  `riemannZeta`, the analytic continuation), `zero of $\zeta$`, `nontrivial zero of the
  Riemann zeta function` (a zero that is none of `-2, -4, …`, as in Mathlib's
  `RiemannHypothesis`), and complex numbers `on the critical line` (`Re z = 1/2`, also `is on the
  critical line`) and, after the noun, `in the critical strip` (`0 < Re z < 1`).

There is no order on `ℂ`: `z\le w` is refused with a finding.

The names of the constants are how they are written (`Leanify/Render.lean`): an
operator, `#` for the argument, or nothing for a real number taken as a complex one. -/

namespace Leanify.Complex
open Build

/-- The complex numbers: the field's base type. -/
abbrev C : Ty := .base 0

/-! The indices of the constants (in their own namespace, apart from Mathlib's
`Complex.I`, `Complex.exp`, …). -/
namespace Const
def ofReal : Nat := 0
def add : Nat := 1
def sub : Nat := 2
def mul : Nat := 3
def div : Nat := 4
def neg : Nat := 5
def pow : Nat := 6
def abs : Nat := 7
def conj : Nat := 8
def re : Nat := 9
def im : Nat := 10
def exp : Nat := 11
def I : Nat := 12
def sum : Nat := 13
def prod : Nat := 14
def entire : Nat := 15
def holomorphicOn : Nat := 16
def boundedOn : Nat := 17
def constantOn : Nat := 18
def openSet : Nat := 19
def connectedSet : Nat := 20
def hasDerivAt : Nat := 21
def polyC : Nat := 22
def zeta : Nat := 23
def nontrivialZero : Nat := 24
def cos : Nat := 25
def sin : Nat := 26
def cosh : Nat := 27
def sinh : Nat := 28
def tanh : Nat := 29
def tan : Nat := 30
def arg : Nat := 31
def log : Nat := 32
def cot : Nat := 33
def arctan : Nat := 34
def completedZeta : Nat := 35
def jacobiTheta : Nat := 36
def sqrt : Nat := 37
def slitPlane : Nat := 38
def upperHalfPlane : Nat := 39
def gammaR : Nat := 40
def gammaC : Nat := 41
def digamma : Nat := 42
def cpow : Nat := 43
def theta2 : Nat := 44
def theta2Deriv : Nat := 45
def betaIntegral : Nat := 46
def partialGamma : Nat := 47
def notInteger : Nat := 48
def hypergeometric : Nat := 49
end Const
open Const in

def vocab : Vocab where
  types := [w!"\\mathbb{C}"]
  consts := [.real ⟶ C, C ⟶ C ⟶ C, C ⟶ C ⟶ C, C ⟶ C ⟶ C, C ⟶ C ⟶ C, C ⟶ C, C ⟶ .real ⟶ C,
    C ⟶ .real, C ⟶ C, C ⟶ .real, C ⟶ .real, C ⟶ C, C,
    .real ⟶ .real ⟶ (.real ⟶ C) ⟶ C, .real ⟶ .real ⟶ (.real ⟶ C) ⟶ C,
    (C ⟶ C) ⟶ .prop, (C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop, (C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop,
    (C ⟶ .prop) ⟶ (C ⟶ C) ⟶ .prop, (C ⟶ .prop) ⟶ .prop, (C ⟶ .prop) ⟶ .prop,
    (C ⟶ C) ⟶ C ⟶ C ⟶ .prop, (C ⟶ C) ⟶ .prop, C ⟶ C, C ⟶ .prop, C ⟶ C, C ⟶ C,
    C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ .real, C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ C,
    C ⟶ .prop, C ⟶ .prop, C ⟶ C, C ⟶ C, C ⟶ C, C ⟶ C ⟶ C,
    C ⟶ C ⟶ C, C ⟶ C ⟶ C, C ⟶ C ⟶ C, C ⟶ .real ⟶ C, C ⟶ .prop, C ⟶ C ⟶ C ⟶ C ⟶ C]
  constNames := [w!"", w!"+", w!"-", w!"\\cdot", w!"/", w!"-", w!"^", w!"\\lvert #\\rvert",
    w!"\\overline{#}", w!"\\operatorname{Re}(#)", w!"\\operatorname{Im}(#)", w!"\\exp(#)",
    w!"\\mathrm{i}", w!"\\sum", w!"\\prod", w!"\\operatorname{Entire}", w!"\\operatorname{Holomorphic}",
    w!"\\operatorname{Bounded}", w!"\\operatorname{Constant}", w!"\\operatorname{Open}", w!"\\operatorname{Connected}",
    w!"\\operatorname{HasDerivAt}", w!"\\operatorname{Polynomial}", w!"\\zeta(#)", w!"\\operatorname{NontrivialZero}",
    w!"\\cos(#)", w!"\\sin(#)", w!"\\cosh(#)", w!"\\sinh(#)", w!"\\tanh(#)", w!"\\tan(#)",
    w!"\\arg(#)", w!"\\log(#)", w!"\\cot(#)", w!"\\arctan(#)", w!"\\Lambda(#)", w!"\\theta(#)", w!"\\operatorname{sqrt}(#)",
    w!"\\operatorname{SlitPlane}", w!"\\operatorname{UpperHalfPlane}", w!"\\Gamma_{\\mathbb{R}}(#)", w!"\\Gamma_{\\mathbb{C}}(#)",
    w!"\\psi(#)", w!"\\operatorname{cpow}(#1,#2)",
    w!"\\theta(#1,#2)", w!"\\theta'(#1,#2)", w!"\\mathrm{B}(#1,#2)", w!"\\Gamma_{\\le #2}(#1)", w!"\\operatorname{NotInteger}", w!"\\operatorname{hyp}"]
  constLean := [w!"Leanify.Complex.Lean.ofReal", w!"Leanify.Complex.Lean.add", w!"Leanify.Complex.Lean.sub",
    w!"Leanify.Complex.Lean.mul", w!"Leanify.Complex.Lean.div", w!"Leanify.Complex.Lean.neg",
    w!"Leanify.Complex.powNat", w!"Leanify.Complex.Lean.abs", w!"Leanify.Complex.Lean.conj",
    w!"Leanify.Complex.Lean.re", w!"Leanify.Complex.Lean.im", w!"Complex.exp", w!"Complex.I",
    w!"Leanify.Complex.finSum", w!"Leanify.Complex.finProd", w!"Leanify.Complex.Entire",
    w!"Leanify.Complex.HolomorphicOn", w!"Leanify.Complex.BoundedOn", w!"Leanify.Complex.ConstantOn",
    w!"Leanify.Complex.OpenSet", w!"Leanify.Complex.ConnectedSet", w!"Leanify.Complex.HasDerivAtC",
    w!"Leanify.Complex.PolyC", w!"Leanify.Complex.zeta", w!"Leanify.Complex.NontrivialZero",
    w!"Complex.cos", w!"Complex.sin", w!"Complex.cosh", w!"Complex.sinh", w!"Complex.tanh", w!"Complex.tan",
    w!"Complex.arg", w!"Complex.log", w!"Complex.cot", w!"Leanify.Complex.arctanC",
    w!"Leanify.Complex.completedZeta", w!"Leanify.Complex.jacobiThetaC", w!"Leanify.Complex.sqrtC",
    w!"Leanify.Complex.InSlitPlane", w!"Leanify.Complex.InUpperHalfPlane", w!"Leanify.Complex.gammaRC",
    w!"Leanify.Complex.gammaCC", w!"Leanify.Complex.digammaC", w!"Leanify.Complex.cpowC",
    w!"Leanify.Complex.theta2C", w!"Leanify.Complex.theta2DerivC", w!"Leanify.Complex.betaIntegralC",
    w!"Leanify.Complex.partialGammaC", w!"Leanify.Complex.NotIntegerC", w!"Leanify.Complex.hypergeometricC"]
  typeLean := [(w!"Complex", w!"Leanify.Complex.Lean.zero")]
  modules := [w!"Leanify.Library.ComplexModel"]
  nouns := [
    { sing := phrase!"complex number", plural := phrase!"complex numbers", ty := C,
      pred := close (lamT C (fun _ => tt) fun _ => tt), doc := "a complex number (Mathlib `ℂ`)" },
    { sing := phrase!"entire function", plural := phrase!"entire functions", ty := C ⟶ C, pred := .const entire,
      doc := "complex differentiable at every point (Mathlib `Differentiable ℂ`)" },
    { sing := phrase!"subset $v$ of $\\mathbb{C}$", plural := phrase!"subsets $v$ of $\\mathbb{C}$", ty := C ⟶ .prop,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun _ => tt), doc := "a set of complex numbers" },
    { sing := phrase!"set of complex numbers", plural := phrase!"sets of complex numbers", ty := C ⟶ .prop,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun _ => tt), doc := "(Mathlib `Set ℂ`)" },
    { sing := phrase!"polynomial with complex coefficients", plural := phrase!"polynomials with complex coefficients", ty := C ⟶ C,
      pred := .const polyC, doc := "a polynomial function `z ↦ p(z)` for some `p ∈ ℂ[X]` (Mathlib `Polynomial.eval`)" },
    { sing := phrase!"complex polynomial", plural := phrase!"complex polynomials", ty := C ⟶ C,
      pred := .const polyC, doc := "a polynomial with complex coefficients (Mathlib `Polynomial ℂ`)" },
    { sing := phrase!"nontrivial zero $v$ of the Riemann zeta function", plural := phrase!"nontrivial zeros $v$ of the Riemann zeta function",
      ty := C, pred := .const nontrivialZero,
      doc := "`ζ(ρ) = 0`, and `ρ` is none of `-2, -4, …` (Mathlib `riemannZeta`, as in `RiemannHypothesis`)" },
    { sing := phrase!"nontrivial zero $v$ of $\\zeta$", plural := phrase!"nontrivial zeros $v$ of $\\zeta$",
      ty := C, pred := .const nontrivialZero, doc := "a nontrivial zero of the Riemann zeta function" },
    { sing := phrase!"zero $v$ of the Riemann zeta function", plural := phrase!"zeros $v$ of the Riemann zeta function", ty := C,
      pred := close (lamT C (fun _ => tt) fun z => and (ne z (app (const ofReal) (num 1))) (eq (app (const zeta) z) (app (const ofReal) (num 0)))),
      doc := "`ρ ≠ 1` with `ζ(ρ) = 0`" },
    { sing := phrase!"zero $v$ of $\\zeta$", plural := phrase!"zeros $v$ of $\\zeta$", ty := C,
      pred := close (lamT C (fun _ => tt) fun z => and (ne z (app (const ofReal) (num 1))) (eq (app (const zeta) z) (app (const ofReal) (num 0)))),
      doc := "`ρ ≠ 1` with `ζ(ρ) = 0`" },
    { sing := phrase!"domain in $\\mathbb{C}$", plural := phrase!"domains in $\\mathbb{C}$", ty := C ⟶ .prop,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun u => and (app (const openSet) u) (app (const connectedSet) u)),
      doc := "an open connected set of complex numbers" }]
  mods := [
    { phrase := phrase!"entire", prenominal := true, ty := C ⟶ C, pred := .const entire,
      doc := "complex differentiable at every point (Mathlib `Differentiable ℂ`)" },
    { phrase := phrase!"bounded", prenominal := true, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => app2 (const boundedOn) (lamT C (fun _ => tt) fun _ => tt) f),
      doc := "`‖f(z)‖ ≤ M` for all `z`" },
    { phrase := phrase!"constant", prenominal := true, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => app2 (const constantOn) (lamT C (fun _ => tt) fun _ => tt) f),
      doc := "`f(z) = f(w)` for all `z`, `w`" },
    { phrase := phrase!"nonconstant", prenominal := true, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => not (app2 (const constantOn) (lamT C (fun _ => tt) fun _ => tt) f)),
      doc := "not constant" },
    { phrase := phrase!"holomorphic on $v$", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun u => lamT (C ⟶ C) (fun _ => tt) fun f => app2 (const holomorphicOn) u f),
      doc := "complex differentiable at the points of `U` (Mathlib `DifferentiableOn ℂ`)" },
    { phrase := phrase!"holomorphic", prenominal := true, ty := C ⟶ C, onDomain := true,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun u => lamT (C ⟶ C) (fun _ => tt) fun f => app2 (const holomorphicOn) u f),
      doc := "on the domain of the signature `f\\colon U\\to\\mathbb{C}` (Mathlib `DifferentiableOn ℂ`)" },
    { phrase := phrase!"with a root in $v$", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun u => lamT (C ⟶ C) (fun _ => tt) fun f =>
        exT C fun z => and (app u z) (eq (app f z) (app (const ofReal) (num 0)))),
      doc := "`f(z) = 0` for some `z ∈ U` (also `has a root in $U$`)" },
    { phrase := phrase!"with a zero in $v$", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ .prop) (fun _ => tt) fun u => lamT (C ⟶ C) (fun _ => tt) fun f =>
        exT C fun z => and (app u z) (eq (app f z) (app (const ofReal) (num 0)))),
      doc := "`f(z) = 0` for some `z ∈ U`" },
    { phrase := phrase!"with a root", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => exT C fun z => eq (app f z) (app (const ofReal) (num 0))),
      doc := "`f(z) = 0` for some complex number `z`" },
    { phrase := phrase!"with a complex root", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => exT C fun z => eq (app f z) (app (const ofReal) (num 0))),
      doc := "`f(z) = 0` for some complex number `z` (also `has a complex root`)" },
    { phrase := phrase!"nonzero", prenominal := true, ty := C,
      pred := close (lamT C (fun _ => tt) fun z => not (eq z (app (const ofReal) (num 0)))), doc := "`z ≠ 0`" },
    { phrase := phrase!"real", prenominal := true, ty := C,
      pred := close (lamT C (fun _ => tt) fun z => eq (app (const im) z) (num 0)), doc := "`Im z = 0`" },
    { phrase := phrase!"on the critical line", prenominal := false, ty := C,
      pred := close (lamT C (fun _ => tt) fun z => eq (app (const re) z) (div (num 1) (num 2))), doc := "`Re z = 1/2`" },
    { phrase := phrase!"in the critical strip", prenominal := false, ty := C,
      pred := close (lamT C (fun _ => tt) fun z => and (lt (num 0) (app (const re) z)) (lt (app (const re) z) (num 1))),
      doc := "`0 < Re z < 1`" },
    { phrase := phrase!"in the slit plane", prenominal := false, ty := C, pred := .const slitPlane,
      doc := "`Re z > 0` or `Im z ≠ 0`: not on `(-∞, 0]` (Mathlib `Complex.slitPlane`)" },
    { phrase := phrase!"in the complement of the integers", prenominal := false, ty := C, pred := .const notInteger,
      doc := "not an integer (Mathlib `Complex.integerComplement`)" },
    { phrase := phrase!"in the upper half-plane", prenominal := false, ty := C, pred := .const upperHalfPlane,
      doc := "`Im z > 0` (Mathlib `UpperHalfPlane.upperHalfPlaneSet`)" },
    { phrase := phrase!"of modulus $v$", prenominal := false, ty := C,
      pred := close (lamR fun r => lamT C (fun _ => tt) fun z => eq (app (const abs) z) r), doc := "`|z| = r`" },
    { phrase := phrase!"with modulus $v$", prenominal := false, ty := C,
      pred := close (lamR fun r => lamT C (fun _ => tt) fun z => eq (app (const abs) z) r), doc := "`|z| = r`" },
    { phrase := phrase!"without zeros", prenominal := false, ty := C ⟶ C,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => allT C fun z => not (eq (app f z) (app (const ofReal) (num 0)))),
      doc := "`f(z) ≠ 0` for every complex number `z` (also `has no zeros`)" },
    { phrase := phrase!"open", prenominal := true, ty := C ⟶ .prop, pred := .const openSet, doc := "(Mathlib `IsOpen`)" },
    { phrase := phrase!"connected", prenominal := true, ty := C ⟶ .prop, pred := .const connectedSet,
      doc := "nonempty, and connected (Mathlib `IsConnected`)" }]
  adjectives := [
    { words := [w!"on", w!"the", w!"critical", w!"line"], ty := C,
      pred := close (lamT C (fun _ => tt) fun z => eq (app (const re) z) (div (num 1) (num 2))), doc := "`Re z = 1/2`" },
    { words := [w!"holomorphic"], ty := C ⟶ C, onDomain := true,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => lamT (C ⟶ .prop) (fun _ => tt) fun d => app2 (const holomorphicOn) d f),
      doc := "on the domain of its signature, or on the set after `on` (Mathlib `DifferentiableOn ℂ`)" },
    { words := [w!"bounded"], ty := C ⟶ C, onDomain := true,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => lamT (C ⟶ .prop) (fun _ => tt) fun d => app2 (const boundedOn) d f),
      doc := "`‖f(z)‖ ≤ M` on the domain" },
    { words := [w!"constant"], ty := C ⟶ C, onDomain := true,
      pred := close (lamT (C ⟶ C) (fun _ => tt) fun f => lamT (C ⟶ .prop) (fun _ => tt) fun d => app2 (const constantOn) d f),
      doc := "the same value at any two points of the domain" }]
  methods := [
    ⟨C, .ofReal, ofReal, "a real number `x` as the complex number `(x : ℂ)`", none⟩,
    ⟨C, .add, add, "`z + w`", none⟩, ⟨C, .sub, sub, "`z - w`", none⟩, ⟨C, .mul, mul, "`z * w`", none⟩,
    ⟨C, .div, div, "`z / w`, for `w ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun _ => lamT C (fun _ => tt) fun w => not (eq w (app (const ofReal) (num 0))))⟩, ⟨C, .neg, neg, "`-z`", none⟩,
    ⟨C, .pow, pow, "`z ^ n`, for a natural number `n`", none⟩, ⟨C, .abs, abs, "the modulus `‖z‖`", none⟩,
    ⟨C, .decor w!"\\overline", conj, "the conjugate `starRingEnd ℂ z`", none⟩,
    ⟨C, .decor w!"\\bar", conj, "the conjugate `starRingEnd ℂ z`", none⟩,
    ⟨C, .fn w!"\\Re", re, "the real part `z.re`", none⟩, ⟨C, .fn w!"Re", re, "the real part `z.re`", none⟩,
    ⟨C, .fn w!"\\Im", im, "the imaginary part `z.im`", none⟩, ⟨C, .fn w!"Im", im, "the imaginary part `z.im`", none⟩,
    ⟨C, .fn w!"\\exp", exp, "`Complex.exp z` (also `e^{z}`)", none⟩,
    ⟨C, .fn w!"\\cos", cos, "the complex cosine `Complex.cos z`", none⟩,
    ⟨C, .fn w!"\\sin", sin, "the complex sine `Complex.sin z`", none⟩,
    ⟨C, .fn w!"\\cosh", cosh, "the complex hyperbolic cosine `Complex.cosh z`", none⟩,
    ⟨C, .fn w!"\\sinh", sinh, "the complex hyperbolic sine `Complex.sinh z`", none⟩,
    ⟨C, .fn w!"\\tanh", tanh, "the complex hyperbolic tangent `Complex.tanh z`, for `cosh z ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun z => not (eq (app (const cosh) z) (app (const ofReal) (num 0))))⟩,
    ⟨C, .fn w!"\\tan", tan, "the complex tangent `Complex.tan z`, for `cos z ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun z => not (eq (app (const cos) z) (app (const ofReal) (num 0))))⟩,
    ⟨C, .fn w!"\\arg", arg, "the argument `Complex.arg z` in `(-π, π]`, for `z ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun z => not (eq z (app (const ofReal) (num 0))))⟩,
    ⟨C, .fn w!"\\log", log, "the principal logarithm `Complex.log z`, for `z ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun z => not (eq z (app (const ofReal) (num 0))))⟩,
    ⟨C, .fn w!"\\cot", cot, "the complex cotangent `Complex.cot z`, for `sin z ≠ 0`",
      some (close <| lamT C (fun _ => tt) fun z => not (eq (app (const sin) z) (app (const ofReal) (num 0))))⟩,
    ⟨C, .fn w!"\\arctan", arctan, "the complex arctangent `Complex.arctan z`, for `z ≠ ±i`",
      some (close <| lamT C (fun _ => tt) fun z => and (not (eq z (const I))) (not (eq z (app (const neg) (const I)))))⟩,
    ⟨C, .fn w!"\\zeta", zeta, "the Riemann zeta function `riemannZeta s` of a complex number, for `s ≠ 1` (the analytic continuation; Mathlib `riemannZeta`)",
      some (close <| lamT C (fun _ => tt) fun z => not (eq z (app (const ofReal) (num 1))))⟩,
    ⟨C ⟶ C, .decor w!"'", hasDerivAt, "`f'`, the complex derivative: at `z`, the `d` with `HasDerivAt f d z` (Mathlib `deriv`), defined where `f` is complex differentiable (on the domain of the signature `f\\colon U\\to\\mathbb{C}`)", none⟩,
    ⟨C, .sum, sum, "`∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k`", none⟩, ⟨C, .prod, prod, "`∏ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f k`", none⟩]
  notions := [
    { name := phrase!"completed Riemann zeta function at $v$", ty := C ⟶ C, value := .const completedZeta,
      doms := [some (close <| lamT C (fun _ => tt) fun s =>
        and (not (eq s (app (const ofReal) (num 0)))) (not (eq s (app (const ofReal) (num 1)))))],
      doc := "`Λ(s) = π^{-s/2} Γ(s/2) ζ(s)`, for `s ≠ 0, 1` (Mathlib `completedRiemannZeta`)" },
    { name := phrase!"Jacobi theta function at $v$", ty := C ⟶ C, value := .const jacobiTheta,
      doms := [some (close <| lamT C (fun _ => tt) fun t => lt (num 0) (app (const im) t))],
      doc := "`θ(τ) = ∑_{n ∈ ℤ} exp(π i n² τ)`, for `Im τ > 0` (Mathlib `jacobiTheta`)" },
    { name := phrase!"principal square root of $v$", ty := C ⟶ C, value := .const sqrt,
      doc := "`z^{1/2} = exp(log z / 2)`, `0` at `0` (Mathlib `Complex.sqrt`)" },
    { name := phrase!"real Gamma factor at $v$", ty := C ⟶ C, value := .const gammaR,
      doms := [some (close <| lamT C (fun _ => tt) fun s => allR fun n =>
        imp (isNat n) (not (eq s (app (const ofReal) (Build.neg (Build.mul (num 2) n))))))],
      doc := "Deligne's archimedean factor `π^{-s/2} Γ(s/2)`, for `s ≠ 0, -2, -4, …` (Mathlib `Complex.Gammaℝ`)" },
    { name := phrase!"complex Gamma factor at $v$", ty := C ⟶ C, value := .const gammaC,
      doms := [some (close <| lamT C (fun _ => tt) fun s => allR fun n =>
        imp (isNat n) (not (eq s (app (const ofReal) (Build.neg n)))))],
      doc := "Deligne's archimedean factor `2 (2π)^{-s} Γ(s)`, for `s ≠ 0, -1, -2, …` (Mathlib `Complex.Gammaℂ`)" },
    { name := phrase!"digamma function at $v$", ty := C ⟶ C, value := .const digamma,
      doms := [some (close <| lamT C (fun _ => tt) fun s => allR fun n =>
        imp (isNat n) (not (eq s (app (const ofReal) (Build.neg n)))))],
      doc := "`ψ(s) = Γ'(s)/Γ(s)`, for `s ≠ 0, -1, -2, …` (Mathlib `Complex.digamma`)" },
    { name := phrase!"principal value of $v$ to the power $v$", ty := C ⟶ C ⟶ C, value := .const cpow,
      doc := "`z^w = exp(w log z)` for `z ≠ 0`, `0^0 = 1`, `0^w = 0` (Mathlib `Complex.cpow`)" },
    { name := phrase!"Jacobi theta function of $v$ and $v$", ty := C ⟶ C ⟶ C, value := .const theta2,
      doc := "`θ(z, τ) = ∑ exp(2πi n z + πi n² τ)` over the integers `n` (Mathlib `jacobiTheta₂`)" },
    { name := phrase!"Jacobi theta derivative of $v$ and $v$", ty := C ⟶ C ⟶ C, value := .const theta2Deriv,
      doc := "the derivative of `θ(z, τ)` in `z` (Mathlib `jacobiTheta₂'`)" },
    { name := phrase!"beta integral of $v$ and $v$", ty := C ⟶ C ⟶ C, value := .const betaIntegral,
      doc := "`∫_0^1 x^{u-1} (1-x)^{v-1} dx` (Mathlib `Complex.betaIntegral`)" },
    { name := phrase!"partial Gamma function of $v$ up to $v$", ty := C ⟶ .real ⟶ C, value := .const partialGamma,
      doc := "`∫_0^X e^{-x} x^{s-1} dx` (Mathlib `Complex.partialGamma`)" },
    { name := phrase!"hypergeometric function with parameters $v$, $v$ and $v$ at $v$", ty := C ⟶ C ⟶ C ⟶ C ⟶ C,
      value := .const hypergeometric,
      doc := "Gauss's `₂F₁(a, b; c; z)`, the sum of its power series (Mathlib `ordinaryHypergeometric`, at the complex numbers)" }]
  symbols := [
    { sym := w!"\\mathbb{C}", ty := C, doc := "the complex numbers (Mathlib `ℂ`), as a domain" },
    { sym := w!"\\mathrm{i}", ty := C, const := some I, doc := "the imaginary unit (Mathlib `Complex.I`)" }]

end Leanify.Complex

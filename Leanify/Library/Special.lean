import Leanify.Library.Core

/-! # Vocabulary: special functions and constants

The gamma and beta functions, the Riemann zeta function on `(1, ∞)`, the Bernoulli numbers,
the sinc function, the Euler–Mascheroni constant and the golden ratio. `\Gamma(x)` and
`\zeta(s)` are symbols of the field (an article that names it does not use these letters for
anything else); the others are notions (`We write $B(x,y)$ for the beta function of $x$ and
$y$.`).

The functions have domains: `\Gamma` is defined except at `0, -1, -2, …`, the beta function
for positive arguments, `\zeta` for `s > 1` (Mathlib's `riemannZeta` has values elsewhere, by
analytic continuation; an article that uses them has to say so). The Lean meanings are
Mathlib's (`Real.Gamma`, `bernoulli`, `Real.sinc`, `Real.eulerMascheroniConstant`) or written
in `Leanify/Library/SpecialModel.lean`. -/

namespace Leanify.Special
open Build Core

/-! The indices of the constants (apart from the names of their meanings). -/
namespace Const
def gamma : Nat := 0
def beta : Nat := 1
def zeta : Nat := 2
def bernoulli : Nat := 3
def sinc : Nat := 4
def eulerGamma : Nat := 5
def logTo : Nat := 6
def goldenConj : Nat := 7
def posLog : Nat := 8
def bernoulliFun : Nat := 9
def smoothTransition : Nat := 10
def holderConjugate : Nat := 11
def liouvilleWith : Nat := 12
def stirlingSeq : Nat := 13
def wallis : Nat := 14
def sign : Nat := 15
def expNegInvGlue : Nat := 16
def sqrtTwoAddSeries : Nat := 17
end Const
open Const

/-- Not `0, -1, -2, …`. -/
def gammaDom : Tm := predR fun x => not (and (isInt x) (le x (num 0)))
def posDom : Tm := predR fun x => lt (num 0) x
def zetaDom : Tm := predR fun s => lt (num 1) s
/-- A base of logarithms: positive, not `1`. -/
def baseDom : Tm := predR fun b => and (lt (num 0) b) (not (eq b (num 1)))

/-- `(1 + √5)/2`. -/
def golden : Tm := close <| div (add (num 1) (app2 (prim .rpow) (num 5) (div (num 1) (num 2)))) (num 2)

def vocab : Vocab where
  consts := [.real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real, .real ⟶ .real ⟶ .real,
    .real, .real ⟶ .real, .real ⟶ .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .prop, .real ⟶ .real ⟶ .prop,
    .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real, .real ⟶ .real ⟶ .real]
  constNames := [w!"\\Gamma", w!"\\mathrm{B}", w!"\\zeta", w!"B_{#}", w!"\\operatorname{sinc}", w!"\\gamma", w!"\\log_{#2}(#1)",
    w!"\\psi_{\\mathrm{gold}}", w!"\\log^{+}", w!"B_{#1}(#2)", w!"\\operatorname{smoothTransition}",
    w!"\\operatorname{HolderConjugate}(#1,#2)", w!"\\operatorname{LiouvilleWith}(#1,#2)",
    w!"\\operatorname{stirlingSeq}", w!"\\operatorname{W}", w!"\\operatorname{sign}",
    w!"\\operatorname{expNegInvGlue}", w!"\\operatorname{sqrtTwoAddSeries}(#1,#2)"]
  constLean := [w!"Real.Gamma", w!"Leanify.Special.beta", w!"Leanify.Special.zeta", w!"Leanify.Special.bernoulli",
    w!"Real.sinc", w!"Real.eulerMascheroniConstant", w!"Leanify.Special.logTo", w!"Leanify.Special.goldenConj",
    w!"Leanify.Special.posLog", w!"Leanify.Special.bernoulliFun", w!"Leanify.Special.smoothTransition",
    w!"Leanify.Special.IsHolderConjugate", w!"Leanify.Special.IsLiouvilleWith", w!"Leanify.Special.stirlingSeq",
    w!"Leanify.Special.wallis", w!"Leanify.Special.sign",
    w!"Leanify.Special.expNegInvGlue", w!"Leanify.Special.sqrtTwoAddSeries"]
  modules := [w!"Leanify.Library.SpecialModel"]
  symbols := [
    { sym := w!"\\Gamma", ty := Ty.rfun, const := some gamma, doms := [some gammaDom],
      doc := "the gamma function, except at `0, -1, -2, …` (Mathlib `Real.Gamma`)" },
    { sym := w!"\\zeta", ty := Ty.rfun, const := some zeta, doms := [some zetaDom],
      doc := "the Riemann zeta function `∑ n^{-s}`, for `s > 1` (Mathlib `riemannZeta`)" }]
  notions := [
    { name := phrase!"gamma function", value := close (lamT .real (fun x => app (lift gammaDom) x) fun x =>
        app (const gamma) x), ty := Ty.rfun, doc := "`Γ(x) = ∫_0^∞ t^{x-1} e^{-t} dt`, extended (Mathlib `Real.Gamma`)" },
    { name := phrase!"beta function of $v$ and $v$", value := .const beta, ty := .real ⟶ .real ⟶ .real,
      doms := [some posDom, some posDom], doc := "`B(x,y) = Γ(x)Γ(y)/Γ(x+y)`, for `x, y > 0`" },
    { name := phrase!"Riemann zeta function", value := close (lamT .real (fun s => app (lift zetaDom) s) fun s =>
        app (const zeta) s), ty := Ty.rfun, doc := "`ζ(s) = ∑_{n ≥ 1} n^{-s}`, for `s > 1`" },
    { name := phrase!"$v$th Bernoulli number", value := .const bernoulli, ty := .real ⟶ .real,
      doms := [some nonnegInt], doc := "`B_0 = 1`, `B_1 = -1/2`, `B_2 = 1/6`, … (Mathlib `bernoulli`)" },
    { name := phrase!"sinc function", value := .const sinc, ty := Ty.rfun,
      doc := "`sin x / x`, and `1` at `0` (Mathlib `Real.sinc`)" },
    { name := phrase!"Euler-Mascheroni constant", value := .const eulerGamma, ty := .real,
      doc := "`γ = lim (H_n - log n)` (Mathlib `Real.eulerMascheroniConstant`)" },
    { name := phrase!"Euler's constant", value := .const eulerGamma, ty := .real,
      doc := "`γ = lim (H_n - log n)` (Mathlib `Real.eulerMascheroniConstant`)" },
    { name := phrase!"logarithm of $v$ to the base $v$", value := .const logTo, ty := .real ⟶ .real ⟶ .real,
      doms := [some posDom, some baseDom], doc := "`log x / log b`, for `x > 0`, `b > 0`, `b ≠ 1` (Mathlib `Real.logb b x`)" },
    { name := phrase!"base-$v$ logarithm of $v$", value := close <| lamR fun b => lamR fun x => app2 (const logTo) x b,
      ty := .real ⟶ .real ⟶ .real, doms := [some baseDom, some posDom],
      doc := "`log x / log b`, for `x > 0`, `b > 0`, `b ≠ 1` (Mathlib `Real.logb b x`)" },
    { name := phrase!"golden ratio", value := golden, ty := .real, doc := "`(1 + √5)/2` (Mathlib `goldenRatio`)" },
    { name := phrase!"conjugate of the golden ratio", value := .const goldenConj, ty := .real,
      doc := "`ψ = (1 - √5)/2` (Mathlib `Real.goldenConj`)" },
    { name := phrase!"positive part of the logarithm of $v$", value := .const posLog, ty := .real ⟶ .real,
      doc := "`log⁺ x = max(0, log x)` (Mathlib `Real.posLog`)" },
    { name := phrase!"$v$th Bernoulli polynomial at $v$", value := .const bernoulliFun, ty := .real ⟶ .real ⟶ .real,
      doms := [some nonnegInt, none], doc := "`B_k(x)`, with `B_1(x) = x - 1/2` (Mathlib `bernoulliFun`)" },
    { name := phrase!"smooth transition function", value := .const smoothTransition, ty := Ty.rfun,
      doc := "a smooth function equal to `0` on `(-∞, 0]` and to `1` on `[1, ∞)` (Mathlib `Real.smoothTransition`)" },
    { name := phrase!"$v$th term of the Stirling sequence", value := .const stirlingSeq, ty := .real ⟶ .real,
      doms := [some nonnegInt], doc := "`n!/(√(2n) (n/e)^n)`, which tends to `√π` (Mathlib `Stirling.stirlingSeq`)" },
    { name := phrase!"$v$th Wallis product", value := .const wallis, ty := .real ⟶ .real,
      doms := [some nonnegInt], doc := "`∏_{i<k} (2i+2)/(2i+1) · (2i+2)/(2i+3)`, which tends to `π/2` (Mathlib `Real.Wallis.W`)" },
    { name := phrase!"signum of $v$", value := .const sign, ty := .real ⟶ .real,
      doc := "`1`, `0` or `-1` as `x` is positive, zero or negative (Mathlib `Real.sign`)" },
    { name := phrase!"flat exponential of $v$", value := .const expNegInvGlue, ty := .real ⟶ .real,
      doc := "`exp(-1/x)` for `x > 0` and `0` for `x ≤ 0`, a smooth function that is flat at `0` (Mathlib `expNegInvGlue`)" },
    { name := phrase!"$v$th nested square root of two starting at $v$", ty := .real ⟶ .real ⟶ .real,
      value := close <| lamR fun n => lamR fun x => app2 (const sqrtTwoAddSeries) x n, doms := [some nonnegInt, none],
      doc := "`√(2 + √(2 + ⋯ √(2 + x)))` with `n` square roots (Mathlib `Real.sqrtTwoAddSeries x n`)" }]
  mods := [
    { phrase := phrase!"Hölder conjugate to $v$", prenominal := false, ty := .real,
      pred := close <| lamR fun q => lamR fun p => app2 (const holderConjugate) p q,
      doc := "`p, q > 0` with `1/p + 1/q = 1` (Mathlib `Real.HolderConjugate`)" },
    { phrase := phrase!"Liouville with exponent $v$", prenominal := false, ty := .real,
      pred := close <| lamR fun p => lamR fun x => app2 (const liouvilleWith) p x,
      doc := "`|x - m/n| < C n^{-p}` for infinitely many `n` and some `C` (Mathlib `LiouvilleWith`)" }]

end Leanify.Special

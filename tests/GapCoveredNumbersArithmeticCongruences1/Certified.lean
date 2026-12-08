import GapCoveredNumbersArithmeticCongruences1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredNumbersArithmeticCongruences1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredNumbersArithmeticCongruences1 "article.tex" using GapCoveredNumbersArithmeticCongruences1.Proofs

import GapCoveredNumbersArithmetic1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredNumbersArithmetic1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredNumbersArithmetic1 "article.tex" using GapCoveredNumbersArithmetic1.Proofs

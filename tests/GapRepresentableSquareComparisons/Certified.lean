import GapRepresentableSquareComparisons.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRepresentableSquareComparisons.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRepresentableSquareComparisons "article.tex" using GapRepresentableSquareComparisons.Proofs

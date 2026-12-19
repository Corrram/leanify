import GapFinitePolynomialCoordinates.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinitePolynomialCoordinates.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinitePolynomialCoordinates "article.tex" using GapFinitePolynomialCoordinates.Proofs

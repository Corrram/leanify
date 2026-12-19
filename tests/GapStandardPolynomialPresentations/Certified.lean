import GapStandardPolynomialPresentations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStandardPolynomialPresentations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStandardPolynomialPresentations "article.tex" using GapStandardPolynomialPresentations.Proofs

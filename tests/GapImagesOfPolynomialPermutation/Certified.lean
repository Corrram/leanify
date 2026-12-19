import GapImagesOfPolynomialPermutation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfPolynomialPermutation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfPolynomialPermutation "article.tex" using GapImagesOfPolynomialPermutation.Proofs
